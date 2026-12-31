import Catalogue.StrictlyUpperTriangularMatrixAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Rat.Floor
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Catalogue.Rosowski
import OpenTanuki.Complexity.Taylor

/-! For `n ≥ 3`, multiplication of `n × n` strictly upper triangular matrices needs `(n - 2)^2`
products, every product is an operation, and `(n - 1)(n - 2)/2 ≤ (n - 2)^2`; for `n ≤ 2` the bound
is zero. -/

namespace StrictlyUpperTriangularMatrixAlgebras.R003743
open OpenTanuki Catalogue


/-- A homogeneous linear form is a combination of the variables. -/
theorem exists_linear_combination {F : Type*} [Field F] {N : ℕ} {p : MvPolynomial (Fin N) F}
    (hp : p.IsHomogeneous 1) : ∃ g : Fin N → F, ∑ i, g i • MvPolynomial.X i = p := by
  apply (Submodule.mem_span_range_iff_exists_fun F).mp
  rw [← MvPolynomial.homogeneousSubmodule_one_eq_span_X]
  exact hp

/-- The coefficient of `X_v` in a combination of the variables. -/
theorem coeff_linear_combination {F : Type*} [Field F] {N : ℕ} (g : Fin N → F) (v : Fin N) :
    (∑ i, g i • MvPolynomial.X i : MvPolynomial (Fin N) F).coeff (Finsupp.single v 1) = g v := by
  classical
  simp [MvPolynomial.coeff_X, Finsupp.single_left_inj one_ne_zero]

/-- A linear form whose coefficient at `X_v` is zero does not change when `X_v` is set to zero. -/
theorem aeval_update_zero {F : Type*} [Field F] {N : ℕ} {p : MvPolynomial (Fin N) F}
    (hp : p.IsHomogeneous 1) (v : Fin N) (hv : p.coeff (Finsupp.single v 1) = 0) :
    MvPolynomial.aeval (Function.update MvPolynomial.X v 0) p = p := by
  classical
  obtain ⟨g, rfl⟩ := exists_linear_combination hp
  rw [coeff_linear_combination] at hv
  simp only [map_sum, map_smul, MvPolynomial.aeval_X]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = v
  · subst hi
    simp [hv]
  · rw [Function.update_of_ne hi]

/-- A smaller set of polynomials needs no more products. -/
theorem quadraticSpan_mono {F : Type*} [Field F] {N s : ℕ} {S T : Set (MvPolynomial (Fin N) F)}
    (h : StraightLine.QuadraticSpan T s) (hST : S ⊆ T) : StraightLine.QuadraticSpan S s := by
  obtain ⟨a, b, ha, hb, hT⟩ := h
  exact ⟨a, b, ha, hb, hST.trans hT⟩

/-- Elimination of one variable for a set of polynomials: if some member depends on `X_v`, a factor
of one product involves `X_v`, and substituting for `X_v` the solution of that factor vanishing
removes one product. The substitution fixes every other variable. -/
theorem quadraticSpan_drop {F : Type*} [Field F] {N s : ℕ} {S : Set (MvPolynomial (Fin N) F)}
    (hq : StraightLine.QuadraticSpan S (s + 1)) (v : Fin N)
    (hdep : ∃ g ∈ S, MvPolynomial.aeval (Function.update MvPolynomial.X v 0) g ≠ g) :
    ∃ L : Fin N → MvPolynomial (Fin N) F, (∀ i, (L i).IsHomogeneous 1) ∧
      (∀ i, i ≠ v → L i = MvPolynomial.X i) ∧
      StraightLine.QuadraticSpan (MvPolynomial.aeval L '' S) s := by
  classical
  obtain ⟨a, b, ha, hb, hspan⟩ := hq
  have hex : ∃ t, (a t).coeff (Finsupp.single v 1) ≠ 0 ∨ (b t).coeff (Finsupp.single v 1) ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_or, not_not] at hcon
    obtain ⟨g, hg, ho⟩ := hdep
    apply ho
    have hfix : ∀ p ∈ Submodule.span F (Set.range fun t => a t * b t),
        MvPolynomial.aeval (Function.update MvPolynomial.X v 0) p = p := by
      intro p hp
      induction hp using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨t, rfl⟩ := hx
        rw [map_mul, aeval_update_zero (ha t) v (hcon t).1, aeval_update_zero (hb t) v (hcon t).2]
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, hx, hy]
      | smul c x _ hx => rw [map_smul, hx]
    exact hfix _ (hspan hg)
  obtain ⟨t0, ht0⟩ := hex
  obtain ⟨c0, hc0, hκ, hkill⟩ : ∃ c0 : MvPolynomial (Fin N) F, c0.IsHomogeneous 1 ∧
      c0.coeff (Finsupp.single v 1) ≠ 0 ∧
      ∀ L : Fin N → MvPolynomial (Fin N) F, MvPolynomial.aeval L c0 = 0 →
        MvPolynomial.aeval L (a t0 * b t0) = 0 := by
    rcases ht0 with h | h
    · exact ⟨a t0, ha t0, h, fun L hL => by rw [map_mul, hL, zero_mul]⟩
    · exact ⟨b t0, hb t0, h, fun L hL => by rw [map_mul, hL, mul_zero]⟩
  set κ := c0.coeff (Finsupp.single v 1)
  let L : Fin N → MvPolynomial (Fin N) F :=
    Function.update MvPolynomial.X v (MvPolynomial.X v - MvPolynomial.C κ⁻¹ * c0)
  have hLi : ∀ i, i ≠ v → L i = MvPolynomial.X i := fun i hi => Function.update_of_ne hi _ _
  have hLhom : ∀ i, (L i).IsHomogeneous 1 := by
    intro i
    by_cases hi : i = v
    · subst hi
      simp only [L, Function.update_self]
      exact (MvPolynomial.isHomogeneous_X F _).sub (hc0.C_mul _)
    · rw [hLi i hi]
      exact MvPolynomial.isHomogeneous_X F _
  have hc0L : MvPolynomial.aeval L c0 = 0 := by
    obtain ⟨g0, hg0⟩ := exists_linear_combination hc0
    have hgv : g0 v = κ := by rw [← coeff_linear_combination g0 v, hg0]
    have hsum : MvPolynomial.aeval L c0 = c0 + g0 v • (L v - MvPolynomial.X v) := by
      conv_lhs => rw [← hg0]
      simp only [map_sum, map_smul, MvPolynomial.aeval_X]
      have : ∀ i, g0 i • L i = g0 i • MvPolynomial.X i +
          (if i = v then g0 v • (L v - MvPolynomial.X v) else 0) := by
        intro i
        by_cases hi : i = v
        · subst hi; simp [smul_sub]
        · simp [hi, hLi i hi]
      rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, hg0,
        Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true]
    rw [hsum, hgv]
    simp only [L, Function.update_self, sub_sub_cancel_left, smul_neg]
    rw [MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ hκ,
      MvPolynomial.C_1, one_mul, add_neg_cancel]
  have h0 := hkill L hc0L
  refine ⟨L, hLhom, hLi, fun j => MvPolynomial.aeval L (a (t0.succAbove j)),
    fun j => MvPolynomial.aeval L (b (t0.succAbove j)), fun j => ?_, fun j => ?_, ?_⟩
  · simpa only [mul_one] using (ha _).aeval L hLhom
  · simpa only [mul_one] using (hb _).aeval L hLhom
  · rintro _ ⟨g, hg, rfl⟩
    have hm := Submodule.mem_map_of_mem (f := (MvPolynomial.aeval L).toLinearMap) (hspan hg)
    rw [Submodule.map_span, ← Set.range_comp] at hm
    refine Submodule.span_le.mpr ?_ hm
    rintro _ ⟨t, rfl⟩
    simp only [Function.comp_apply, AlgHom.toLinearMap_apply]
    by_cases ht : t = t0
    · subst ht
      rw [h0]
      exact Submodule.zero_mem _
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq ht
      rw [map_mul]
      exact Submodule.subset_span ⟨j, rfl⟩

/-- A set containing a nonzero polynomial needs a product. -/
theorem quadraticSpan_pos {F : Type*} [Field F] {N s : ℕ} {S : Set (MvPolynomial (Fin N) F)}
    (hq : StraightLine.QuadraticSpan S s) {g : MvPolynomial (Fin N) F} (hg : g ∈ S) (h0 : g ≠ 0) :
    ∃ s', s = s' + 1 := by
  rcases s with _ | s
  · obtain ⟨a, b, -, -, hs⟩ := hq
    have h := hs hg
    simp only [Set.range_eq_empty, Submodule.span_empty] at h
    exact absurd ((Submodule.mem_bot F).mp h) h0
  · exact ⟨s, rfl⟩

/-- Removing a member that depends on `X_w`, when no other member involves `X_w`, removes a
product. -/
theorem quadraticSpan_drop_one {F : Type*} [Field F] {N s : ℕ} {S : Set (MvPolynomial (Fin N) F)}
    {g0 : MvPolynomial (Fin N) F} (hq : StraightLine.QuadraticSpan (insert g0 S) s) (w : Fin N)
    (hdep : MvPolynomial.aeval (Function.update MvPolynomial.X w 0) g0 ≠ g0)
    (hfix : ∀ L : Fin N → MvPolynomial (Fin N) F, (∀ i, i ≠ w → L i = MvPolynomial.X i) →
      ∀ g ∈ S, MvPolynomial.aeval L g = g) :
    ∃ s', s = s' + 1 ∧ StraightLine.QuadraticSpan S s' := by
  obtain ⟨s', rfl⟩ := quadraticSpan_pos hq (Set.mem_insert g0 S) (fun h => hdep (by rw [h, map_zero]))
  obtain ⟨L, -, hLi, hq'⟩ := quadraticSpan_drop hq w ⟨g0, Set.mem_insert g0 S, hdep⟩
  refine ⟨s', rfl, quadraticSpan_mono hq' fun g hg => ⟨g, Set.mem_insert_of_mem _ hg, ?_⟩⟩
  exact hfix L hLi g hg

/-- Elimination of two variables `X_v` and `X_w` that occur in no other member, from a member
with the terms `X_p X_w` and `c X_v X_q`: two products fewer suffice for the other members. -/
theorem quadraticSpan_drop_two {F : Type*} [Field F] {N s : ℕ} {S : Set (MvPolynomial (Fin N) F)}
    {g0 : MvPolynomial (Fin N) F} (hq : StraightLine.QuadraticSpan (insert g0 S) s)
    (v w p q : Fin N) (hvw : v ≠ w) (hpv : p ≠ v) (hpw : p ≠ w) (hqv : q ≠ v) (hqw : q ≠ w)
    (hpq : p ≠ q) (c : F) (hc : c ≠ 0) (R : MvPolynomial (Fin N) F)
    (hg0 : g0 = MvPolynomial.X p * MvPolynomial.X w + c • (MvPolynomial.X v * MvPolynomial.X q) + R)
    (hfix : ∀ L : Fin N → MvPolynomial (Fin N) F, (∀ i, i ≠ v → i ≠ w → L i = MvPolynomial.X i) →
      MvPolynomial.aeval L R = R ∧ ∀ g ∈ S, MvPolynomial.aeval L g = g) :
    ∃ s', s = s' + 2 ∧ StraightLine.QuadraticSpan S s' := by
  classical
  have hXX (a b : Fin N) : (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin N) F) ≠ 0 :=
    mul_ne_zero (MvPolynomial.X_ne_zero a) (MvPolynomial.X_ne_zero b)
  have hv0 : MvPolynomial.aeval (Function.update MvPolynomial.X v 0) g0 =
      MvPolynomial.X p * MvPolynomial.X w + R := by
    have hR := (hfix (Function.update MvPolynomial.X v 0) fun i hi _ => Function.update_of_ne hi _ _).1
    rw [hg0, map_add, map_add, hR, map_smul, map_mul, map_mul]
    simp [Function.update_of_ne hpv, Function.update_of_ne hvw.symm, Function.update_of_ne hqv]
  have hdep1 : MvPolynomial.aeval (Function.update MvPolynomial.X v 0) g0 ≠ g0 := by
    rw [hv0, hg0]
    intro h
    have h' : c • (MvPolynomial.X v * MvPolynomial.X q : MvPolynomial (Fin N) F) = 0 := by
      linear_combination h.symm
    exact (smul_ne_zero hc (hXX v q)) h'
  obtain ⟨s1, rfl⟩ := quadraticSpan_pos hq (Set.mem_insert g0 S)
    (fun h => hdep1 (by rw [h, map_zero]))
  obtain ⟨L1, hL1, hL1i, hq1⟩ := quadraticSpan_drop hq v ⟨g0, Set.mem_insert g0 S, hdep1⟩
  have hS1 : MvPolynomial.aeval L1 '' insert g0 S = insert (MvPolynomial.aeval L1 g0) S := by
    rw [Set.image_insert_eq]
    congr 1
    ext g
    constructor
    · rintro ⟨g', hg', rfl⟩
      rwa [(hfix L1 fun i hi _ => hL1i i hi).2 g' hg']
    · intro hg
      exact ⟨g, hg, (hfix L1 fun i hi _ => hL1i i hi).2 g hg⟩
  rw [hS1] at hq1
  have hg1 : MvPolynomial.aeval L1 g0 =
      MvPolynomial.X p * MvPolynomial.X w + c • (L1 v * MvPolynomial.X q) + R := by
    have hR := (hfix L1 fun i hi _ => hL1i i hi).1
    rw [hg0, map_add, map_add, hR, map_smul, map_mul, map_mul, MvPolynomial.aeval_X,
      MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X, hL1i p hpv, hL1i w hvw.symm,
      hL1i q hqv]
  have hdep2 : MvPolynomial.aeval (Function.update MvPolynomial.X w 0)
      (MvPolynomial.aeval L1 g0) ≠ MvPolynomial.aeval L1 g0 := by
    intro h
    rw [hg1] at h
    have hR := (hfix (Function.update MvPolynomial.X w 0) fun i _ hi => Function.update_of_ne hi _ _).1
    rw [map_add, map_add, hR, map_smul, map_mul, map_mul] at h
    simp only [MvPolynomial.aeval_X, Function.update_self, Function.update_of_ne hpw,
      Function.update_of_ne hqw, mul_zero, zero_add] at h
    have h2 := congrArg (MvPolynomial.aeval (R := F)
      (Function.update (MvPolynomial.X : Fin N → MvPolynomial (Fin N) F) q 0)) h
    simp only [map_add, map_smul, map_mul, MvPolynomial.aeval_X, Function.update_self, mul_zero,
      smul_zero, zero_add, add_zero, Function.update_of_ne hpq, Function.update_of_ne hqw.symm] at h2
    have h4 : (MvPolynomial.X p * MvPolynomial.X w : MvPolynomial (Fin N) F) = 0 := by
      linear_combination -h2
    exact hXX p w h4
  obtain ⟨s2, hs2, hq2⟩ := quadraticSpan_drop_one hq1 w hdep2
    (fun L hL g hg => (hfix L fun i _ hi => hL i hi).2 g hg)
  exact ⟨s2, by omega, hq2⟩

/-- The entry `(p, q)` of the product of two strictly upper triangular matrices whose entries are
the variables `x p j` and `y j q`. -/
noncomputable def sutEntry {F : Type*} [Field F] {N : ℕ} (x y : ℕ → ℕ → Fin N) (p q : ℕ) :
    MvPolynomial (Fin N) F :=
  ∑ j ∈ Finset.Ioo p q, MvPolynomial.X (x p j) * MvPolynomial.X (y j q)

/-- The entries `(p, q)` with `q ≥ p + 2` and `q < n`, the nonzero entries of the product of two
strictly upper triangular `n × n` matrices. -/
def sutSet {F : Type*} [Field F] {N : ℕ} (x y : ℕ → ℕ → Fin N) (n : ℕ) :
    Set (MvPolynomial (Fin N) F) :=
  {g | ∃ p q, p + 2 ≤ q ∧ q < n ∧ g = sutEntry x y p q}

/-- A substitution that fixes the variables of a sum of products of variables fixes the sum. -/
theorem aeval_sum_fix {F : Type*} [Field F] {N : ℕ} (L : Fin N → MvPolynomial (Fin N) F)
    (s : Finset ℕ) (a b : ℕ → Fin N)
    (h : ∀ j ∈ s, L (a j) = MvPolynomial.X (a j) ∧ L (b j) = MvPolynomial.X (b j)) :
    MvPolynomial.aeval (R := F) L (∑ j ∈ s, MvPolynomial.X (a j) * MvPolynomial.X (b j)) =
      ∑ j ∈ s, MvPolynomial.X (a j) * MvPolynomial.X (b j) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, (h j hj).1, (h j hj).2]

/-- Every quadratic algorithm for the entries of the product of two strictly upper triangular
`n × n` matrices uses `(n - 2)^2` products: the entries of the last column with `q - p ≥ 3` lose
two products each when `x_{p,n-1}` and `y_{p+1,n}` are eliminated, the entry `(n - 2, n)` loses one
when `y_{n-1,n}` is eliminated, and what remains is the problem of size `n - 1`. -/
theorem le_sutSet {F : Type*} [Field F] {N : ℕ} (x y : ℕ → ℕ → Fin N) (n0 : ℕ)
    (hx : ∀ p j p' j', p < j → j < n0 → p' < j' → j' < n0 → x p j = x p' j' → p = p' ∧ j = j')
    (hy : ∀ p j p' j', p < j → j < n0 → p' < j' → j' < n0 → y p j = y p' j' → p = p' ∧ j = j')
    (hxy : ∀ p j p' j', p < j → j < n0 → p' < j' → j' < n0 → x p j ≠ y p' j') :
    ∀ n, 2 ≤ n → n ≤ n0 → ∀ s, StraightLine.QuadraticSpan (sutSet (F := F) x y n) s →
      (n - 2) ^ 2 ≤ s := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => intro _ s _; simp
  | succ n hn ih =>
    intro hn0 s hq
    -- the sets with the entries `(p, n)` for `p ≥ t` added
    let A : ℕ → Set (MvPolynomial (Fin N) F) := fun t =>
      sutSet x y n ∪ {g | ∃ p, t ≤ p ∧ p + 2 ≤ n ∧ g = sutEntry x y p n}
    have hA0 : sutSet (F := F) x y (n + 1) = A 0 := by
      ext g
      simp only [sutSet, A, Set.mem_union, Set.mem_ofPred_eq, zero_le, true_and]
      constructor
      · rintro ⟨p, q, hpq, hq, rfl⟩
        by_cases hqn : q < n
        · exact Or.inl ⟨p, q, hpq, hqn, rfl⟩
        · exact Or.inr ⟨p, by omega, by rw [show q = n by omega]⟩
      · rintro (⟨p, q, hpq, hq, rfl⟩ | ⟨p, hp, rfl⟩)
        · exact ⟨p, q, hpq, by omega, rfl⟩
        · exact ⟨p, n, hp, by omega, rfl⟩
    -- facts about the variables
    have hfixS : ∀ (L : Fin N → MvPolynomial (Fin N) F) (V : Set (Fin N)),
        (∀ i, i ∉ V → L i = MvPolynomial.X i) →
        ∀ p q, (∀ j ∈ Finset.Ioo p q, x p j ∉ V ∧ y j q ∉ V) →
          MvPolynomial.aeval L (sutEntry (F := F) x y p q) = sutEntry x y p q := by
      intro L V hL p q hpq
      exact aeval_sum_fix L _ _ _ fun j hj => ⟨hL _ (hpq j hj).1, hL _ (hpq j hj).2⟩
    have key : ∀ u, u ≤ n - 2 → ∀ s, StraightLine.QuadraticSpan (A (n - 2 - u)) s →
        (n - 2) ^ 2 + 2 * u + 1 ≤ s := by
      intro u
      induction u with
      | zero =>
        intro _ s hq
        have hA : A (n - 2 - 0) = insert (sutEntry x y (n - 2) n) (sutSet x y n) := by
          ext g
          simp only [A, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff]
          constructor
          · rintro (h | ⟨p, hp, hp2, rfl⟩)
            · exact Or.inr h
            · exact Or.inl (by rw [show p = n - 2 by omega])
          · rintro (rfl | h)
            · exact Or.inr ⟨n - 2, le_refl _, by omega, rfl⟩
            · exact Or.inl h
        rw [hA] at hq
        have he : sutEntry (F := F) x y (n - 2) n =
            MvPolynomial.X (x (n - 2) (n - 1)) * MvPolynomial.X (y (n - 1) n) := by
          have : Finset.Ioo (n - 2) n = {n - 1} := by
            ext j; simp only [Finset.mem_Ioo, Finset.mem_singleton]; omega
          simp only [sutEntry, this, Finset.sum_singleton]
        obtain ⟨s', rfl, hq'⟩ := quadraticSpan_drop_one hq (y (n - 1) n) (by
            rw [he, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, Function.update_self,
              mul_zero]
            exact (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)).symm)
          (by
            rintro L hL g ⟨p, q, hpq, hqn, rfl⟩
            refine hfixS L {y (n - 1) n} (fun i hi => hL i hi) p q fun j hj => ?_
            simp only [Finset.mem_Ioo] at hj
            refine ⟨fun h => hxy p j (n - 1) n (by omega) (by omega) (by omega) (by omega) h, ?_⟩
            intro h
            have := hy j q (n - 1) n (by omega) (by omega) (by omega) (by omega) h
            omega)
        have := ih (by omega) s' hq'
        omega
      | succ u ihu =>
        intro hu s hq
        set t := n - 2 - (u + 1) with ht
        have ht1 : n - 2 - u = t + 1 := by omega
        have hA : A t = insert (sutEntry x y t n) (A (t + 1)) := by
          ext g
          simp only [A, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff]
          constructor
          · rintro (h | ⟨p, hp, hp2, rfl⟩)
            · exact Or.inr (Or.inl h)
            · by_cases hpt : p = t
              · exact Or.inl (by rw [hpt])
              · exact Or.inr (Or.inr ⟨p, by omega, hp2, rfl⟩)
          · rintro (rfl | h | ⟨p, hp, hp2, rfl⟩)
            · exact Or.inr ⟨t, le_refl _, by omega, rfl⟩
            · exact Or.inl h
            · exact Or.inr ⟨p, by omega, hp2, rfl⟩
        rw [hA] at hq
        have hsplit : sutEntry (F := F) x y t n =
            MvPolynomial.X (x t (t + 1)) * MvPolynomial.X (y (t + 1) n) +
              (1 : F) • (MvPolynomial.X (x t (n - 1)) * MvPolynomial.X (y (n - 1) n)) +
              ∑ j ∈ Finset.Ioo (t + 1) (n - 1), MvPolynomial.X (x t j) * MvPolynomial.X (y j n) := by
          have h1 : t + 1 ∈ Finset.Ioo t n := by simp only [Finset.mem_Ioo]; omega
          have h2 : n - 1 ∈ (Finset.Ioo t n).erase (t + 1) := by
            simp only [Finset.mem_erase, Finset.mem_Ioo]; omega
          have h3 : ((Finset.Ioo t n).erase (t + 1)).erase (n - 1) = Finset.Ioo (t + 1) (n - 1) := by
            ext j; simp only [Finset.mem_erase, Finset.mem_Ioo]; omega
          unfold sutEntry
          rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ h2, h3, one_smul, add_assoc]
        obtain ⟨s', rfl, hq'⟩ := quadraticSpan_drop_two hq (x t (n - 1)) (y (t + 1) n)
          (x t (t + 1)) (y (n - 1) n)
          (hxy t (n - 1) (t + 1) n (by omega) (by omega) (by omega) (by omega))
          (fun h => by have := hx t (t + 1) t (n - 1) (by omega) (by omega) (by omega) (by omega) h; omega)
          (hxy t (t + 1) (t + 1) n (by omega) (by omega) (by omega) (by omega))
          (fun h => hxy t (n - 1) (n - 1) n (by omega) (by omega) (by omega) (by omega) h.symm)
          (fun h => by have := hy (n - 1) n (t + 1) n (by omega) (by omega) (by omega) (by omega) h; omega)
          (hxy t (t + 1) (n - 1) n (by omega) (by omega) (by omega) (by omega))
          1 one_ne_zero _ hsplit (by
            intro L hL
            have hL' : ∀ i, i ∉ ({x t (n - 1), y (t + 1) n} : Set (Fin N)) → L i = MvPolynomial.X i :=
              fun i hi => hL i (fun h => hi (Or.inl h)) (fun h => hi (Or.inr h))
            refine ⟨aeval_sum_fix L _ _ _ fun j hj => ?_, ?_⟩
            · simp only [Finset.mem_Ioo] at hj
              refine ⟨hL _ (fun h => ?_) (fun h => ?_), hL _ (fun h => ?_) (fun h => ?_)⟩
              · have := hx t j t (n - 1) (by omega) (by omega) (by omega) (by omega) h; omega
              · exact hxy t j (t + 1) n (by omega) (by omega) (by omega) (by omega) h
              · exact hxy t (n - 1) j n (by omega) (by omega) (by omega) (by omega) h.symm
              · have := hy j n (t + 1) n (by omega) (by omega) (by omega) (by omega) h; omega
            · rintro g (⟨p, q, hpq, hqn, rfl⟩ | ⟨p, hp, hp2, rfl⟩)
              · refine hfixS L _ hL' p q fun j hj => ?_
                simp only [Finset.mem_Ioo] at hj
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
                refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_, fun h => ?_⟩
                · have := hx p j t (n - 1) (by omega) (by omega) (by omega) (by omega) h; omega
                · exact hxy p j (t + 1) n (by omega) (by omega) (by omega) (by omega) h
                · exact hxy t (n - 1) j q (by omega) (by omega) (by omega) (by omega) h.symm
                · have := hy j q (t + 1) n (by omega) (by omega) (by omega) (by omega) h; omega
              · refine hfixS L _ hL' p n fun j hj => ?_
                simp only [Finset.mem_Ioo] at hj
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
                refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_, fun h => ?_⟩
                · have := hx p j t (n - 1) (by omega) (by omega) (by omega) (by omega) h; omega
                · exact hxy p j (t + 1) n (by omega) (by omega) (by omega) (by omega) h
                · exact hxy t (n - 1) j n (by omega) (by omega) (by omega) (by omega) h.symm
                · have := hy j n (t + 1) n (by omega) (by omega) (by omega) (by omega) h; omega)
        rw [← ht1] at hq'
        have := ihu (by omega) s' hq'
        omega
    have h := key (n - 2) le_rfl s (by rw [show n - 2 - (n - 2) = 0 by omega, ← hA0]; exact hq)
    have : (n + 1 - 2) ^ 2 = (n - 2) ^ 2 + 2 * (n - 2) + 1 := by
      have h' : n + 1 - 2 = (n - 2) + 1 := by omega
      rw [h']
      ring
    omega

/-- A program with `c` products for quadratic forms gives a quadratic algorithm with `c`
products. -/
theorem quadraticComplexity_le_multiplicativeComplexity {F : Type*} [Field F] {m n k : ℕ}
    (T : Tensor m n k F) :
    StraightLine.quadraticComplexity T.bilinearPolynomial ≤
      StraightLine.multiplicativeComplexity T.bilinearPolynomial := by
  obtain ⟨l, P, outs, hP, hcost⟩ := (Nat.sInf_mem (T.exists_computableWithin_bilinearPolynomial
    StraightLine.Costs.multiplicative) : StraightLine.ComputableWithin
      StraightLine.Costs.multiplicative T.bilinearPolynomial
      (StraightLine.multiplicativeComplexity T.bilinearPolynomial))
  obtain ⟨a, b, ha, hb, hspan⟩ := P.exists_quadraticProducts
  refine (StraightLine.quadraticComplexity_le ⟨a, b, ha, hb, fun o => ?_⟩).trans hcost
  have h := hspan (outs o)
  rwa [hP o, MvPolynomial.homogeneousComponent_of_mem (T.bilinearPolynomial_isHomogeneous o)] at h

/-- The index of `E_pj` among the coordinates of the first input, for `p < j < n`. -/
noncomputable def sutX (n : ℕ) (hn : 2 ≤ n) (p j : ℕ) : Fin (n * (n - 1) / 2 + n * (n - 1) / 2) :=
  if h : p < j ∧ j < n then
    Fin.castAdd _ (strictCoord n ⟨p, by omega⟩ ⟨j, h.2⟩ (Fin.lt_def.mpr h.1))
  else ⟨0, by have : 2 * 1 ≤ n * (n - 1) := Nat.mul_le_mul hn (by omega); omega⟩

/-- The index of `E_jq` among the coordinates of the second input, for `j < q < n`. -/
noncomputable def sutY (n : ℕ) (hn : 2 ≤ n) (j q : ℕ) : Fin (n * (n - 1) / 2 + n * (n - 1) / 2) :=
  if h : j < q ∧ q < n then
    Fin.natAdd _ (strictCoord n ⟨j, by omega⟩ ⟨q, h.2⟩ (Fin.lt_def.mpr h.1))
  else ⟨0, by have : 2 * 1 ≤ n * (n - 1) := Nat.mul_le_mul hn (by omega); omega⟩

theorem strictCoord_injective (n : ℕ) (i j i' j' : Fin n) (h : i < j) (h' : i' < j')
    (he : strictCoord n i j h = strictCoord n i' j' h') : i = i' ∧ j = j' := by
  unfold strictCoord at he
  have he' := (Fin.cast_injective _ he)
  have := congrArg Subtype.val (Equiv.injective _ he')
  simp only [Prod.mk.injEq] at this
  exact this

/-- The entry `(p, q)` of the product of two strictly upper triangular matrices is the output of
index `(p, q)` of the multiplication tensor. -/
theorem bilinearPolynomial_sut (n : ℕ) (hn : 2 ≤ n) (p q : Fin n) (hpq : p < q) :
    (structureTensor (StrictlyUpperTriangularMatrixAlgebras.basis n ℂ)).bilinearPolynomial
      (strictCoord n p q hpq) = sutEntry (sutX n hn) (sutY n hn) p q := by
  classical
  have : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective
  apply MvPolynomial.funext
  intro v
  set X : Fin (n * (n - 1) / 2) → ℂ := fun i => v (Fin.castAdd _ i)
  set Y : Fin (n * (n - 1) / 2) → ℂ := fun i => v (Fin.natAdd _ i)
  set XX := (StrictlyUpperTriangularMatrixAlgebras.basis n ℂ).equivFun.symm X
  set YY := (StrictlyUpperTriangularMatrixAlgebras.basis n ℂ).equivFun.symm Y
  have hrX : (StrictlyUpperTriangularMatrixAlgebras.basis n ℂ).repr XX = X := by
    ext i
    rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  have hrY : (StrictlyUpperTriangularMatrixAlgebras.basis n ℂ).repr YY = Y := by
    ext i
    rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  have hXX : ∀ i j : Fin n, (XX : Matrix (Fin n) (Fin n) ℂ) i j =
      if h : i < j then X (strictCoord n i j h) else 0 := by
    intro i j
    split_ifs with h
    · rw [← StrictlyUpperTriangularMatrixAlgebras.basis_repr n ℂ XX i j h, hrX]
    · exact XX.2 i j (not_lt.mp h)
  have hYY : ∀ i j : Fin n, (YY : Matrix (Fin n) (Fin n) ℂ) i j =
      if h : i < j then Y (strictCoord n i j h) else 0 := by
    intro i j
    split_ifs with h
    · rw [← StrictlyUpperTriangularMatrixAlgebras.basis_repr n ℂ YY i j h, hrY]
    · exact YY.2 i j (not_lt.mp h)
  have hlhs : MvPolynomial.eval v ((structureTensor
      (StrictlyUpperTriangularMatrixAlgebras.basis n ℂ)).bilinearPolynomial (strictCoord n p q hpq)) =
      (StrictlyUpperTriangularMatrixAlgebras.basis n ℂ).repr (XX * YY) (strictCoord n p q hpq) := by
    rw [Tensor.bilinearPolynomial_eq_sum]
    simp only [map_sum, map_mul, MvPolynomial.smul_eval, MvPolynomial.eval_X]
    have hprod : XX * YY = ∑ i, ∑ j, (X i * Y j) •
        ((StrictlyUpperTriangularMatrixAlgebras.basis n ℂ) i *
          (StrictlyUpperTriangularMatrixAlgebras.basis n ℂ) j) := by
      simp only [XX, YY, Module.Basis.equivFun_symm_apply, Finset.sum_mul, Finset.mul_sum,
        smul_mul_smul_comm]
      rw [Finset.sum_comm]
    rw [hprod]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul, structureTensor, bilinearTensor, LinearMap.mul_apply']
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [X, Y]
    ring
  rw [hlhs, StrictlyUpperTriangularMatrixAlgebras.basis_repr, NonUnitalSubalgebra.coe_mul,
    Matrix.mul_apply]
  simp only [hXX, hYY]
  unfold sutEntry
  simp only [map_sum, map_mul, MvPolynomial.eval_X]
  let G : ℕ → ℂ := fun k => if h : k < n then
    ((if h' : p < (⟨k, h⟩ : Fin n) then X (strictCoord n p ⟨k, h⟩ h') else 0) *
      (if h' : (⟨k, h⟩ : Fin n) < q then Y (strictCoord n ⟨k, h⟩ q h') else 0)) else 0
  have hconv : (∑ x : Fin n, (if h : p < x then X (strictCoord n p x h) else 0) *
      (if h : x < q then Y (strictCoord n x q h) else 0)) = ∑ k ∈ Finset.range n, G k := by
    rw [← Fin.sum_univ_eq_sum_range G n]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [G, x.isLt, dite_true, Fin.eta]
  rw [hconv, ← Finset.sum_subset (s₁ := Finset.Ioo (p : ℕ) q) (s₂ := Finset.range n)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Ioo] at hk
    have hkn : k < n := by have := q.isLt; omega
    have h1 : p < (⟨k, hkn⟩ : Fin n) := Fin.lt_def.mpr hk.1
    have h2 : (⟨k, hkn⟩ : Fin n) < q := Fin.lt_def.mpr hk.2
    have h3 : (p : ℕ) < k ∧ k < n := ⟨hk.1, hkn⟩
    have h4 : k < (q : ℕ) ∧ (q : ℕ) < n := ⟨hk.2, q.isLt⟩
    simp only [G, hkn, h1, h2, dite_true, X, Y, sutX, sutY, h3, h4, and_self, Fin.eta]
  · intro k hk
    simp only [Finset.mem_Ioo, Finset.mem_range] at hk ⊢
    have := q.isLt
    omega
  · intro k _ hk
    simp only [Finset.mem_Ioo, not_and_or, not_lt] at hk
    simp only [G]
    split_ifs with h h1 h2
    · exfalso
      have e1 := Fin.lt_def.mp h1
      have e2 := Fin.lt_def.mp h2
      simp only at e1 e2
      omega
    all_goals simp


theorem src_main (n : ℕ) (h_n : 3 ≤ n) :
    ((n - 2) ^ 2) ≤ OpenTanuki.StraightLine.multiplicativeComplexity (OpenTanuki.bilinearPolynomials (Catalogue.strictlyUpperTriangularMatrixMultiplication n ℂ)) := by
  have hn : 2 ≤ n := by omega
  have hb := multiplicativeComplexity_bilinearPolynomials_mul
    (StrictlyUpperTriangularMatrixAlgebras.basis n ℂ)
  change (n - 2) ^ 2 ≤ StraightLine.multiplicativeComplexity
    (bilinearPolynomials (LinearMap.mul ℂ (StrictlyUpperTriangularMatrixAlgebras n ℂ)))
  rw [hb]
  refine le_trans ?_ (quadraticComplexity_le_multiplicativeComplexity _)
  have hq : StraightLine.QuadraticWithin
      (structureTensor (StrictlyUpperTriangularMatrixAlgebras.basis n ℂ)).bilinearPolynomial
      (StraightLine.quadraticComplexity
        (structureTensor (StrictlyUpperTriangularMatrixAlgebras.basis n ℂ)).bilinearPolynomial) :=
    Nat.sInf_mem (Tensor.exists_quadraticWithin_bilinearPolynomial _)
  have hspan : StraightLine.QuadraticSpan (sutSet (F := ℂ) (sutX n hn) (sutY n hn) n)
      (StraightLine.quadraticComplexity
        (structureTensor (StrictlyUpperTriangularMatrixAlgebras.basis n ℂ)).bilinearPolynomial) := by
    obtain ⟨a, b, ha, hb, hs⟩ := hq
    refine ⟨a, b, ha, hb, ?_⟩
    rintro _ ⟨p, q, hpq, hqn, rfl⟩
    have h := hs (strictCoord n ⟨p, by omega⟩ ⟨q, hqn⟩ (Fin.lt_def.mpr (by simp; omega)))
    rwa [bilinearPolynomial_sut] at h
  have hx : ∀ p j p' j', p < j → j < n → p' < j' → j' < n →
      sutX n hn p j = sutX n hn p' j' → p = p' ∧ j = j' := by
    intro p j p' j' h1 h2 h3 h4 he
    simp only [sutX, h1, h2, h3, h4, and_self, dite_true] at he
    have he' := strictCoord_injective n _ _ _ _ _ _ (Fin.castAdd_injective _ _ he)
    simp only [Fin.mk.injEq] at he'
    exact he'
  have hy : ∀ p j p' j', p < j → j < n → p' < j' → j' < n →
      sutY n hn p j = sutY n hn p' j' → p = p' ∧ j = j' := by
    intro p j p' j' h1 h2 h3 h4 he
    simp only [sutY, h1, h2, h3, h4, and_self, dite_true] at he
    have he' := strictCoord_injective n _ _ _ _ _ _ (Fin.natAdd_injective _ _ he)
    simp only [Fin.mk.injEq] at he'
    exact he'
  have hxy : ∀ p j p' j', p < j → j < n → p' < j' → j' < n → sutX n hn p j ≠ sutY n hn p' j' := by
    intro p j p' j' h1 h2 h3 h4 he
    simp only [sutX, sutY, h1, h2, h3, h4, and_self, dite_true] at he
    have := congrArg Fin.val he
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    have := (strictCoord n ⟨p, by omega⟩ ⟨j, h2⟩ (Fin.lt_def.mpr h1)).isLt
    omega
  exact le_sutSet (sutX n hn) (sutY n hn) n hx hy hxy n hn le_rfl _ hspan
theorem main (n : ℕ) (h_n : 1 ≤ n) :
    ((((n : ℚ) - (1 : ℚ)) * ((n : ℚ) - (2 : ℚ))) / (2 : ℚ)) ≤ ((OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.StrictlyUpperTriangularMatrixAlgebras.basis n ℂ) (Catalogue.StrictlyUpperTriangularMatrixAlgebras.basis n ℂ) (Catalogue.StrictlyUpperTriangularMatrixAlgebras.basis n ℂ) (Catalogue.strictlyUpperTriangularMatrixMultiplication n ℂ)) : ℕ) : ℚ) := by
  rcases Nat.lt_or_ge n 3 with hn | hn
  · have h0 : ((((n : ℚ) - (1 : ℚ)) * ((n : ℚ) - (2 : ℚ))) / (2 : ℚ)) = 0 := by
      interval_cases n <;> norm_num
    rw [h0]
    exact Nat.cast_nonneg _
  · have h := src_main n hn
    have h2 := multiplicativeComplexity_bilinearPolynomials_le_totalComplexity_coordinatePolynomialsIn
      (StrictlyUpperTriangularMatrixAlgebras.basis n ℂ) (StrictlyUpperTriangularMatrixAlgebras.basis n ℂ)
      (StrictlyUpperTriangularMatrixAlgebras.basis n ℂ)
      (Catalogue.strictlyUpperTriangularMatrixMultiplication n ℂ)
    have h3 : (((n - 2) ^ 2 : ℕ) : ℚ) ≤ ((OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.StrictlyUpperTriangularMatrixAlgebras.basis n ℂ) (Catalogue.StrictlyUpperTriangularMatrixAlgebras.basis n ℂ) (Catalogue.StrictlyUpperTriangularMatrixAlgebras.basis n ℂ) (Catalogue.strictlyUpperTriangularMatrixMultiplication n ℂ)) : ℕ) : ℚ) := by
      exact_mod_cast h.trans h2
    rw [Nat.cast_pow, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat] at h3
    have hn' : (3 : ℚ) ≤ n := by exact_mod_cast hn
    nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ n - 2) (by linarith : (0 : ℚ) ≤ n - 3)]

end StrictlyUpperTriangularMatrixAlgebras.R003743