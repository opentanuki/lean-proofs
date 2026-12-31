import Catalogue.NullFiliformZinbielAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Vandermonde
import OpenTanuki.Catalogue.Rosowski
import Catalogue.RankHelpers.BilinearQuantities

namespace NullFiliformZinbielAlgebras.R004535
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

/-- The output `o` of the null-filiform Zinbiel product on the variables `x a` and `y b`, where
`x a` and `y b` are the coordinates of `e_{a+1}`: `∑_{a+b=o-1} binom(o, b+1) x_a y_b`. -/
noncomputable def zEnt {F : Type*} [Field F] {N : ℕ} (x y : ℕ → Fin N) (o : ℕ) :
    MvPolynomial (Fin N) F :=
  ∑ a ∈ Finset.range o, ((o.choose (o - a) : ℕ) : F) •
    (MvPolynomial.X (x a) * MvPolynomial.X (y (o - 1 - a)))

/-- The outputs `1, …, n - 1`. -/
def zSet {F : Type*} [Field F] {N : ℕ} (x y : ℕ → Fin N) (n : ℕ) : Set (MvPolynomial (Fin N) F) :=
  {g | ∃ o, 1 ≤ o ∧ o < n ∧ g = zEnt x y o}

/-- In characteristic zero, every quadratic algorithm for the outputs `1, …, n - 1` of the
null-filiform Zinbiel product uses `2 n - 3` products: the output `n - 1` contains `x_0 y_{n-2}`
and `(n - 1) x_{n-2} y_0`, and eliminating `x_{n-2}` and `y_{n-2}` removes two products. -/
theorem le_zSet {F : Type*} [Field F] [CharZero F] {N : ℕ} (x y : ℕ → Fin N) (n0 : ℕ)
    (hx : ∀ a a', a < n0 → a' < n0 → x a = x a' → a = a')
    (hy : ∀ b b', b < n0 → b' < n0 → y b = y b' → b = b')
    (hxy : ∀ a b, a < n0 → b < n0 → x a ≠ y b) :
    ∀ n, 2 ≤ n → n ≤ n0 → ∀ s, StraightLine.QuadraticSpan (zSet (F := F) x y n) s →
      2 * n - 3 ≤ s := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro h2 s hq
    have h1 : zEnt (F := F) x y 1 = MvPolynomial.X (x 0) * MvPolynomial.X (y 0) := by
      simp [zEnt]
    obtain ⟨s', rfl⟩ := quadraticSpan_pos hq (g := zEnt x y 1) ⟨1, le_rfl, by omega, rfl⟩
      (by rw [h1]; exact mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _))
    omega
  | succ n hn ih =>
    intro hn0 s hq
    have hS : zSet (F := F) x y (n + 1) = insert (zEnt x y n) (zSet x y n) := by
      ext g
      simp only [zSet, Set.mem_ofPred_eq, Set.mem_insert_iff]
      constructor
      · rintro ⟨o, ho1, hon, rfl⟩
        by_cases h : o = n
        · exact Or.inl (by rw [h])
        · exact Or.inr ⟨o, ho1, by omega, rfl⟩
      · rintro (rfl | ⟨o, ho1, hon, rfl⟩)
        · exact ⟨n, by omega, by omega, rfl⟩
        · exact ⟨o, ho1, by omega, rfl⟩
    rw [hS] at hq
    have hsplit : zEnt (F := F) x y n = MvPolynomial.X (x 0) * MvPolynomial.X (y (n - 1)) +
        ((n : ℕ) : F) • (MvPolynomial.X (x (n - 1)) * MvPolynomial.X (y 0)) +
        ∑ a ∈ Finset.Ioo 0 (n - 1), ((n.choose (n - a) : ℕ) : F) •
          (MvPolynomial.X (x a) * MvPolynomial.X (y (n - 1 - a))) := by
      have h1 : 0 ∈ Finset.range n := by simp only [Finset.mem_range]; omega
      have h2 : n - 1 ∈ (Finset.range n).erase 0 := by
        simp only [Finset.mem_erase, Finset.mem_range]; omega
      have h3 : ((Finset.range n).erase 0).erase (n - 1) = Finset.Ioo 0 (n - 1) := by
        ext a; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ioo]; omega
      unfold zEnt
      rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ h2, h3]
      have e1 : n - (n - 1) = 1 := by omega
      have e2 : n - 1 - (n - 1) = 0 := by omega
      simp only [Nat.sub_zero, Nat.choose_self, Nat.cast_one, one_smul, e1, e2,
        Nat.choose_one_right]
      ring
    obtain ⟨s', rfl, hq'⟩ := quadraticSpan_drop_two hq (x (n - 1)) (y (n - 1)) (x 0) (y 0)
      (hxy _ _ (by omega) (by omega))
      (fun h => by have := hx _ _ (by omega) (by omega) h; omega)
      (hxy _ _ (by omega) (by omega))
      (fun h => hxy _ _ (by omega) (by omega) h.symm)
      (fun h => by have := hy _ _ (by omega) (by omega) h; omega)
      (hxy _ _ (by omega) (by omega))
      ((n : ℕ) : F) (by exact_mod_cast (show n ≠ 0 by omega)) _ hsplit (by
        intro L hL
        refine ⟨?_, ?_⟩
        · rw [map_sum]
          refine Finset.sum_congr rfl fun a ha => ?_
          simp only [Finset.mem_Ioo] at ha
          rw [map_smul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
            hL _ (fun h => by have := hx _ _ (by omega) (by omega) h; omega)
              (hxy _ _ (by omega) (by omega)),
            hL _ (fun h => hxy _ _ (by omega) (by omega) h.symm)
              (fun h => by have := hy _ _ (by omega) (by omega) h; omega)]
        · rintro g ⟨o, ho1, hon, rfl⟩
          unfold zEnt
          rw [map_sum]
          refine Finset.sum_congr rfl fun a ha => ?_
          simp only [Finset.mem_range] at ha
          rw [map_smul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
            hL _ (fun h => by have := hx _ _ (by omega) (by omega) h; omega)
              (hxy _ _ (by omega) (by omega)),
            hL _ (fun h => hxy _ _ (by omega) (by omega) h.symm)
              (fun h => by have := hy _ _ (by omega) (by omega) h; omega)])
    have := ih (by omega) s' hq'
    omega

/-- The coordinate of `e_{a+1}` in the first input. -/
noncomputable def zX (d : ℕ) (hd : 2 ≤ d) (a : ℕ) : Fin (d + d) :=
  if h : a < d then Fin.castAdd d ⟨a, h⟩ else ⟨0, by omega⟩

/-- The coordinate of `e_{b+1}` in the second input. -/
noncomputable def zY (d : ℕ) (hd : 2 ≤ d) (b : ℕ) : Fin (d + d) :=
  if h : b < d then Fin.natAdd d ⟨b, h⟩ else ⟨0, by omega⟩

/-- The outputs of the multiplication tensor of `Z^d_1`. -/
theorem bilinearPolynomial_zinbiel (d : ℕ) (hd : 2 ≤ d) (o : Fin d) :
    (NullFiliformZinbielAlgebras.tensor d ℂ).bilinearPolynomial o =
      zEnt (zX d hd) (zY d hd) o := by
  classical
  rw [Tensor.bilinearPolynomial_eq_sum]
  have hin : ∀ a : Fin d, ∑ b : Fin d, (NullFiliformZinbielAlgebras.tensor d ℂ a b o •
      (MvPolynomial.X (Fin.castAdd d a) : MvPolynomial (Fin (d + d)) ℂ)) *
        MvPolynomial.X (Fin.natAdd d b) =
      if (a : ℕ) < o then (((o : ℕ).choose (o - a) : ℕ) : ℂ) •
        ((MvPolynomial.X (zX d hd a) : MvPolynomial (Fin (d + d)) ℂ) *
          MvPolynomial.X (zY d hd (o - 1 - a))) else 0 := by
    intro a
    by_cases ha : (a : ℕ) < o
    · have hb : (o : ℕ) - 1 - a < d := by have := o.isLt; omega
      rw [Finset.sum_eq_single ⟨(o : ℕ) - 1 - a, hb⟩]
      · have hc : (o : ℕ) + 1 = ((a : ℕ) + 1) + ((o - 1 - a) + 1) := by omega
        have he2 : (o : ℕ) - 1 - a + 1 = o - a := by omega
        have he : (a : ℕ) + 1 + ((o : ℕ) - a) - 1 = o := by omega
        simp only [NullFiliformZinbielAlgebras.tensor, hc, ite_true, he2, he, ha, zX, zY,
          a.isLt, hb, dite_true, Fin.eta, smul_mul_assoc]
      · intro b _ hne
        have : ¬((o : ℕ) + 1 = ((a : ℕ) + 1) + ((b : ℕ) + 1)) := by
          intro h; apply hne; ext; simp only; omega
        simp [NullFiliformZinbielAlgebras.tensor, this]
      · simp
    · simp only [ha, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ => ?_
      have : ¬((o : ℕ) + 1 = ((a : ℕ) + 1) + ((b : ℕ) + 1)) := by omega
      simp [NullFiliformZinbielAlgebras.tensor, this]
  simp only [hin]
  unfold zEnt
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < (o : ℕ) then (((o : ℕ).choose (o - k) : ℕ) : ℂ) •
    ((MvPolynomial.X (zX d hd k) : MvPolynomial (Fin (d + d)) ℂ) *
      MvPolynomial.X (zY d hd (o - 1 - k))) else 0) d,
    Finset.sum_ite, Finset.sum_const_zero, add_zero]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  have := o.isLt
  omega

/-- The structure constants of `Z^{D+1}_1` in terms of factorials:
`binom(a + b + 1, b + 1) = (a + b + 1)! / (a! (b + 1)!)`. -/
theorem zinbiel_coeff (D : ℕ) (a b : Fin D) (o : Fin (D + 1)) :
    NullFiliformZinbielAlgebras.tensor (D + 1) ℂ a.castSucc b.castSucc o =
      if (a : ℕ) + b + 1 = o then
        ((o : ℕ).factorial : ℂ) * (1 / (((a : ℕ).factorial : ℂ) * (((b : ℕ) + 1).factorial : ℂ)))
      else 0 := by
  simp only [NullFiliformZinbielAlgebras.tensor, Fin.val_castSucc]
  by_cases h : (a : ℕ) + b + 1 = o
  · have h' : (o : ℕ) + 1 = (a : ℕ) + 1 + ((b : ℕ) + 1) := by omega
    have he : (a : ℕ) + 1 + ((b : ℕ) + 1) - 1 = o := by omega
    simp only [h', h, ↓reduceIte, he]
    have hfac := Nat.choose_mul_factorial_mul_factorial (n := (o : ℕ)) (k := (b : ℕ) + 1)
      (by omega)
    have hsub : (o : ℕ) - ((b : ℕ) + 1) = a := by omega
    rw [hsub] at hfac
    have hc : (((o : ℕ).choose ((b : ℕ) + 1) : ℕ) : ℂ) * (((b : ℕ) + 1).factorial : ℂ) *
        ((a : ℕ).factorial : ℂ) = ((o : ℕ).factorial : ℂ) := by exact_mod_cast hfac
    have ha : ((a : ℕ).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hb : (((b : ℕ) + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    rw [← hc]
    field_simp
  · have h' : ¬((o : ℕ) + 1 = (a : ℕ) + 1 + ((b : ℕ) + 1)) := by omega
    simp only [h', h, ↓reduceIte]

/-- In characteristic zero, multiplication in `Z^{D+1}_1` has a quadratic algorithm with
`2 D - 1` products: with `A(λ) := ∑_a λ^a x_a / a!` and `B(λ) := ∑_b λ^b y_b / (b + 1)!`, the
products `A(λ_i) B(λ_i)` at `2 D - 1` distinct points determine the coefficients of `A B` by
interpolation, and the output of `e_{o+1}` is `o!` times the coefficient of `λ^{o-1}`. -/
theorem quadraticWithin_zinbiel (D : ℕ) (hD : 1 ≤ D) :
    StraightLine.QuadraticWithin
      (NullFiliformZinbielAlgebras.tensor (D + 1) ℂ).bilinearPolynomial (2 * D - 1) := by
  classical
  let lam : Fin (2 * D - 1) → ℂ := fun i => ((i : ℕ) : ℂ)
  have hlam : Function.Injective lam := fun i j h => Fin.ext (by simpa [lam] using h)
  let xv : Fin D → MvPolynomial (Fin ((D + 1) + (D + 1))) ℂ :=
    fun a => MvPolynomial.X (Fin.castAdd (D + 1) a.castSucc)
  let yv : Fin D → MvPolynomial (Fin ((D + 1) + (D + 1))) ℂ :=
    fun b => MvPolynomial.X (Fin.natAdd (D + 1) b.castSucc)
  let A : Fin (2 * D - 1) → MvPolynomial (Fin ((D + 1) + (D + 1))) ℂ :=
    fun i => ∑ a : Fin D, ((lam i) ^ (a : ℕ) / ((a : ℕ).factorial : ℂ)) • xv a
  let B : Fin (2 * D - 1) → MvPolynomial (Fin ((D + 1) + (D + 1))) ℂ :=
    fun i => ∑ b : Fin D, ((lam i) ^ (b : ℕ) / (((b : ℕ) + 1).factorial : ℂ)) • yv b
  let W : Fin (2 * D - 1) → MvPolynomial (Fin ((D + 1) + (D + 1))) ℂ := fun m =>
    ∑ a : Fin D, ∑ b : Fin D, (if (a : ℕ) + b = m then
      1 / (((a : ℕ).factorial : ℂ) * (((b : ℕ) + 1).factorial : ℂ)) else 0) • (xv a * yv b)
  have hAB : ∀ i, A i * B i = ∑ m : Fin (2 * D - 1), (lam i) ^ (m : ℕ) • W m := by
    intro i
    have hL : A i * B i = ∑ a : Fin D, ∑ b : Fin D,
        ((lam i) ^ (a : ℕ) / ((a : ℕ).factorial : ℂ) *
          ((lam i) ^ (b : ℕ) / (((b : ℕ) + 1).factorial : ℂ))) • (xv a * yv b) := by
      simp only [A, B]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [smul_mul_smul_comm]
    have hR : ∑ m : Fin (2 * D - 1), (lam i) ^ (m : ℕ) • W m = ∑ a : Fin D, ∑ b : Fin D,
        (∑ m : Fin (2 * D - 1), (lam i) ^ (m : ℕ) * (if (a : ℕ) + b = m then
          1 / (((a : ℕ).factorial : ℂ) * (((b : ℕ) + 1).factorial : ℂ)) else 0)) •
            (xv a * yv b) := by
      simp only [W, Finset.smul_sum, smul_smul, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
    rw [hL, hR]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    congr 1
    have hab : (a : ℕ) + b < 2 * D - 1 := by have := a.isLt; have := b.isLt; omega
    rw [Finset.sum_eq_single ⟨(a : ℕ) + b, hab⟩]
    · simp only [ite_true, pow_add]
      have ha : ((a : ℕ).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have hb : (((b : ℕ) + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      field_simp
    · intro m _ hm
      have : ¬((a : ℕ) + b = m) := fun h => hm (Fin.ext h.symm)
      simp [this]
    · simp
  have hdet : (Matrix.vandermonde lam).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hlam
  have hinv : (Matrix.vandermonde lam)⁻¹ * Matrix.vandermonde lam = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  have hW : ∀ m, W m = ∑ i, ((Matrix.vandermonde lam)⁻¹ m i) • (A i * B i) := by
    intro m
    simp only [hAB, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    have h1 : ∀ m' : Fin (2 * D - 1), ∑ i, (Matrix.vandermonde lam)⁻¹ m i * lam i ^ (m' : ℕ) =
        ((Matrix.vandermonde lam)⁻¹ * Matrix.vandermonde lam) m m' := by
      intro m'
      simp [Matrix.mul_apply, Matrix.vandermonde_apply]
    simp only [h1, hinv, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have hAhom : ∀ i, (A i).IsHomogeneous 1 := by
    intro i
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun a _ => ?_
    rw [MvPolynomial.smul_eq_C_mul]
    exact (MvPolynomial.isHomogeneous_X ℂ _).C_mul _
  have hBhom : ∀ i, (B i).IsHomogeneous 1 := by
    intro i
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun a _ => ?_
    rw [MvPolynomial.smul_eq_C_mul]
    exact (MvPolynomial.isHomogeneous_X ℂ _).C_mul _
  refine ⟨A, B, hAhom, hBhom, fun o => ?_⟩
  -- the outputs only involve the first `D` basis elements
  have hT : (NullFiliformZinbielAlgebras.tensor (D + 1) ℂ).bilinearPolynomial o =
      ∑ a : Fin D, ∑ b : Fin D, NullFiliformZinbielAlgebras.tensor (D + 1) ℂ a.castSucc b.castSucc o •
        (xv a * yv b) := by
    rw [Tensor.bilinearPolynomial_eq_sum, Fin.sum_univ_castSucc]
    have hlast : ∀ b : Fin (D + 1), NullFiliformZinbielAlgebras.tensor (D + 1) ℂ (Fin.last D) b o = 0 := by
      intro b
      have : ¬((o : ℕ) + 1 = D + 1 + ((b : ℕ) + 1)) := by have := o.isLt; omega
      simp only [NullFiliformZinbielAlgebras.tensor, Fin.val_last, this, ↓reduceIte]
    simp only [hlast, zero_smul, zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fin.sum_univ_castSucc]
    have hlast' : NullFiliformZinbielAlgebras.tensor (D + 1) ℂ a.castSucc (Fin.last D) o = 0 := by
      have : ¬((o : ℕ) + 1 = (a : ℕ) + 1 + (D + 1)) := by have := o.isLt; omega
      simp only [NullFiliformZinbielAlgebras.tensor, Fin.val_last, Fin.val_castSucc, this,
        ↓reduceIte]
    rw [hlast', zero_smul, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_mul_assoc]
  rw [hT]
  by_cases ho : (o : ℕ) = 0
  · refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
    have : ¬((a : ℕ) + b + 1 = o) := by omega
    rw [zinbiel_coeff]
    simp only [this, ↓reduceIte, zero_smul]
    exact Submodule.zero_mem _
  · have hm : (o : ℕ) - 1 < 2 * D - 1 := by have := o.isLt; omega
    have he : (∑ a : Fin D, ∑ b : Fin D,
        NullFiliformZinbielAlgebras.tensor (D + 1) ℂ a.castSucc b.castSucc o • (xv a * yv b)) =
        (((o : ℕ).factorial : ℂ)) • W ⟨(o : ℕ) - 1, hm⟩ := by
      simp only [W, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [zinbiel_coeff]
      congr 1
      by_cases h : (a : ℕ) + b + 1 = o
      · have h' : (a : ℕ) + b = (o : ℕ) - 1 := by omega
        simp only [h', Nat.sub_add_cancel (show 1 ≤ (o : ℕ) by omega), ↓reduceIte]
      · have h' : ¬((a : ℕ) + b = (o : ℕ) - 1) := by omega
        simp only [h, h', ↓reduceIte, mul_zero]
    rw [he, hW]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_)
    exact Submodule.subset_span ⟨i, rfl⟩


theorem main (d : ℕ) (h_d : 2 ≤ d) :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.nullFiliformZinbielMultiplication d ℂ)) = (2 * d - 3) := by
  have hb : StraightLine.quadraticComplexity
      (bilinearPolynomials (nullFiliformZinbielMultiplication d ℂ)) =
      StraightLine.quadraticComplexity (NullFiliformZinbielAlgebras.tensor d ℂ).bilinearPolynomial :=
    Phase1.quadraticComplexity_bilinearPolynomials_structAlg _
  rw [hb]
  apply le_antisymm
  · obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by omega⟩
    exact (StraightLine.quadraticComplexity_le (quadraticWithin_zinbiel D (by omega))).trans
      (by omega)
  · have hq : StraightLine.QuadraticWithin
        (NullFiliformZinbielAlgebras.tensor d ℂ).bilinearPolynomial
        (StraightLine.quadraticComplexity
          (NullFiliformZinbielAlgebras.tensor d ℂ).bilinearPolynomial) :=
      Nat.sInf_mem (Tensor.exists_quadraticWithin_bilinearPolynomial _)
    have hspan : StraightLine.QuadraticSpan (zSet (F := ℂ) (zX d h_d) (zY d h_d) d)
        (StraightLine.quadraticComplexity
          (NullFiliformZinbielAlgebras.tensor d ℂ).bilinearPolynomial) := by
      obtain ⟨a, b, ha, hb, hs⟩ := hq
      refine ⟨a, b, ha, hb, ?_⟩
      rintro _ ⟨o, ho1, hon, rfl⟩
      have h := hs ⟨o, hon⟩
      rwa [bilinearPolynomial_zinbiel] at h
    have hx : ∀ a a', a < d → a' < d → zX d h_d a = zX d h_d a' → a = a' := by
      intro a a' ha ha' he
      simp only [zX, ha, ha', dite_true] at he
      have := congrArg Fin.val he
      simpa using this
    have hy : ∀ b b', b < d → b' < d → zY d h_d b = zY d h_d b' → b = b' := by
      intro b b' hb hb' he
      simp only [zY, hb, hb', dite_true] at he
      have := congrArg Fin.val he
      simpa using this
    have hxy : ∀ a b, a < d → b < d → zX d h_d a ≠ zY d h_d b := by
      intro a b ha hb he
      simp only [zX, zY, ha, hb, dite_true] at he
      have := congrArg Fin.val he
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    exact le_zSet (zX d h_d) (zY d h_d) d hx hy hxy d h_d le_rfl _ hspan

end NullFiliformZinbielAlgebras.R004535