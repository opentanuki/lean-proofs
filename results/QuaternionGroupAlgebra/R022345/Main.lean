import Catalogue.QuaternionGroupAlgebra
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Catalogue.Rosowski
import OpenTanuki.Complexity.Taylor
import OpenTanuki.Standard.GroupAlgebra

namespace QuaternionGroupAlgebra.R022345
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

/-- The outputs of a tensor whose index `0` is a unit, split into the two unit terms and the
rest. -/
theorem bp_adapted_split {F : Type*} [Field F] {d : ℕ} (T : Tensor (d + 1) (d + 1) (d + 1) F)
    (h0l : ∀ j o, T 0 j o = if j = o then 1 else 0)
    (h0r : ∀ i o, i ≠ 0 → T i 0 o = if i = o then 1 else 0) (o : Fin (d + 1)) (ho : o ≠ 0) :
    T.bilinearPolynomial o =
      MvPolynomial.X (Fin.castAdd (d + 1) 0) * MvPolynomial.X (Fin.natAdd (d + 1) o) +
        (1 : F) • (MvPolynomial.X (Fin.castAdd (d + 1) o) * MvPolynomial.X (Fin.natAdd (d + 1) 0)) +
        ∑ i : Fin d, ∑ j : Fin d, T i.succ j.succ o •
          (MvPolynomial.X (Fin.castAdd (d + 1) i.succ) * MvPolynomial.X (Fin.natAdd (d + 1) j.succ)) := by
  classical
  rw [Tensor.bilinearPolynomial_eq_sum, Fin.sum_univ_succ]
  have hfirst : ∑ j : Fin (d + 1), (T 0 j o • (MvPolynomial.X (Fin.castAdd (d + 1) (0 : Fin (d + 1))) :
      MvPolynomial (Fin (d + 1 + (d + 1))) F)) * MvPolynomial.X (Fin.natAdd (d + 1) j) =
      MvPolynomial.X (Fin.castAdd (d + 1) 0) * MvPolynomial.X (Fin.natAdd (d + 1) o) := by
    rw [Finset.sum_eq_single o]
    · simp [h0l]
    · intro j _ hj; simp [h0l, hj]
    · simp
  rw [hfirst]
  refine (congrArg (MvPolynomial.X (Fin.castAdd (d + 1) 0) *
    MvPolynomial.X (Fin.natAdd (d + 1) o) + ·) ?_).trans (add_assoc _ _ _).symm
  have hrow : ∀ i : Fin d, ∑ j : Fin (d + 1), (T i.succ j o •
      (MvPolynomial.X (Fin.castAdd (d + 1) i.succ) : MvPolynomial (Fin (d + 1 + (d + 1))) F)) *
        MvPolynomial.X (Fin.natAdd (d + 1) j) =
      (if i.succ = o then (1 : F) else 0) •
        (MvPolynomial.X (Fin.castAdd (d + 1) i.succ) * MvPolynomial.X (Fin.natAdd (d + 1) 0)) +
      ∑ j : Fin d, T i.succ j.succ o •
        (MvPolynomial.X (Fin.castAdd (d + 1) i.succ) * MvPolynomial.X (Fin.natAdd (d + 1) j.succ)) := by
    intro i
    rw [Fin.sum_univ_succ, h0r _ _ (Fin.succ_ne_zero i), smul_mul_assoc]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc]
  rw [Finset.sum_congr rfl fun i _ => hrow i, Finset.sum_add_distrib]
  congr 1
  obtain ⟨o', rfl⟩ := Fin.exists_succ_eq.mpr ho
  rw [Finset.sum_eq_single o']
  · simp
  · intro i _ hi
    have : i.succ ≠ o'.succ := fun h => hi (Fin.succ_injective _ h)
    simp [this]
  · simp

/-- In a tensor with a unit at index `0` whose other products only reach basis elements of a
higher level, every quadratic algorithm uses `2 d + 1` products: the output of a basis element of
highest level loses two products when its two variables are eliminated. This is the bound
`2 dim A - 1` for a local algebra with a basis adapted to the powers of its radical. -/
theorem le_adapted {F : Type*} [Field F] {d : ℕ} (T : Tensor (d + 1) (d + 1) (d + 1) F)
    (lev : Fin (d + 1) → ℕ) (hlev0 : lev 0 = 0)
    (h0l : ∀ j o, T 0 j o = if j = o then 1 else 0)
    (h0r : ∀ i o, i ≠ 0 → T i 0 o = if i = o then 1 else 0)
    (hlev : ∀ i j o, i ≠ 0 → j ≠ 0 → T i j o ≠ 0 → lev i < lev o ∧ lev j < lev o) :
    ∀ (A : Finset (Fin (d + 1))), (∀ o ∈ A, o ≠ 0) → ∀ s : ℕ,
      StraightLine.QuadraticSpan (insert (T.bilinearPolynomial 0)
        {g | ∃ o ∈ A, g = T.bilinearPolynomial o}) s → 2 * A.card + 1 ≤ s := by
  classical
  have hX : ∀ a b : Fin (d + 1), Fin.castAdd (d + 1) a ≠ Fin.natAdd (d + 1) b := by
    intro a b h; have := congrArg Fin.val h; simp at this; omega
  have hXX : ∀ a b : Fin (d + 1), Fin.castAdd (d + 1) a = Fin.castAdd (d + 1) b → a = b :=
    fun a b h => Fin.castAdd_injective _ _ h
  have hYY : ∀ a b : Fin (d + 1), Fin.natAdd (d + 1) a = Fin.natAdd (d + 1) b → a = b :=
    fun a b h => Fin.natAdd_injective _ _ h
  -- the unit output
  have hb0 : T.bilinearPolynomial 0 =
      MvPolynomial.X (Fin.castAdd (d + 1) 0) * MvPolynomial.X (Fin.natAdd (d + 1) 0) := by
    rw [Tensor.bilinearPolynomial_eq_sum, Fin.sum_univ_succ]
    rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [h0l, hj]) (by simp)]
    simp only [h0l, ite_true, one_smul]
    rw [add_eq_left]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j = 0
    · subst hj; simp [h0r _ _ (Fin.succ_ne_zero i), Fin.succ_ne_zero i]
    · by_cases hT : T i.succ j 0 = 0
      · simp [hT]
      · have := hlev _ _ _ (Fin.succ_ne_zero i) hj hT
        omega
  intro A
  induction A using Finset.strongInduction with
  | H A ih =>
    intro hA s hq
    by_cases hAe : A = ∅
    · subst hAe
      have hpos := quadraticSpan_pos hq (Set.mem_insert _ _) (by
        rw [hb0]; exact mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _))
      obtain ⟨s', rfl⟩ := hpos
      simp
    · obtain ⟨o, hoA, hmax⟩ := Finset.exists_max_image A lev (Finset.nonempty_iff_ne_empty.mpr hAe)
      have ho : o ≠ 0 := hA o hoA
      have hset : insert (T.bilinearPolynomial 0) {g | ∃ o' ∈ A, g = T.bilinearPolynomial o'} =
          insert (T.bilinearPolynomial o) (insert (T.bilinearPolynomial 0)
            {g | ∃ o' ∈ A.erase o, g = T.bilinearPolynomial o'}) := by
        ext g
        simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨o', ho', rfl⟩)
          · exact Or.inr (Or.inl rfl)
          · by_cases h : o' = o
            · exact Or.inl (by rw [h])
            · exact Or.inr (Or.inr ⟨o', ⟨h, ho'⟩, rfl⟩)
        · rintro (rfl | rfl | ⟨o', ⟨_, ho'⟩, rfl⟩)
          · exact Or.inr ⟨o, hoA, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨o', ho', rfl⟩
      rw [hset] at hq
      -- a substitution away from the variables of `o` fixes the outputs of lower or equal level
      have hfix : ∀ L : Fin (d + 1 + (d + 1)) → MvPolynomial (Fin (d + 1 + (d + 1))) F,
          (∀ i, i ≠ Fin.castAdd (d + 1) o → i ≠ Fin.natAdd (d + 1) o → L i = MvPolynomial.X i) →
          ∀ o' : Fin (d + 1), (o' = 0 ∨ (o' ∈ A ∧ o' ≠ o)) →
            MvPolynomial.aeval L (T.bilinearPolynomial o') = T.bilinearPolynomial o' := by
        intro L hL o' ho'
        rw [Tensor.bilinearPolynomial_eq_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hT : T i j o' = 0
        · simp [hT]
        · rw [map_mul, map_smul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
          have hi : i ≠ o := by
            intro hio
            subst hio
            by_cases hj : j = 0
            · subst hj
              rw [h0r _ _ ho] at hT
              rcases ho' with rfl | ⟨_, hne⟩
              · exact hT (by simp [ho])
              · exact hT (by simp [Ne.symm hne])
            · rcases ho' with rfl | ⟨ho'A, _⟩
              · have := (hlev _ _ _ ho hj hT).1; omega
              · have h1 := (hlev _ _ _ ho hj hT).1
                have h2 := hmax o' ho'A
                omega
          have hj : j ≠ o := by
            intro hjo
            subst hjo
            by_cases hi0 : i = 0
            · subst hi0
              rw [h0l] at hT
              rcases ho' with rfl | ⟨_, hne⟩
              · exact hT (by simp [ho])
              · exact hT (by simp [Ne.symm hne])
            · rcases ho' with rfl | ⟨ho'A, _⟩
              · have := (hlev _ _ _ hi0 ho hT).2; omega
              · have h1 := (hlev _ _ _ hi0 ho hT).2
                have h2 := hmax o' ho'A
                omega
          rw [hL _ (fun h => hi (hXX _ _ h)) (hX _ _), hL _ (fun h => hX _ _ h.symm)
            (fun h => hj (hYY _ _ h))]
      obtain ⟨s', rfl, hq'⟩ := quadraticSpan_drop_two hq (Fin.castAdd (d + 1) o)
        (Fin.natAdd (d + 1) o) (Fin.castAdd (d + 1) 0) (Fin.natAdd (d + 1) 0)
        (hX _ _) (fun h => ho (hXX _ _ h).symm) (hX _ _) (fun h => hX _ _ h.symm)
        (fun h => ho (hYY _ _ h).symm) (hX _ _) (1 : F) one_ne_zero _
        (bp_adapted_split T h0l h0r o ho) (by
          intro L hL
          refine ⟨?_, ?_⟩
          · rw [map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hT : T i.succ j.succ o = 0
            · simp [hT]
            · have h := hlev _ _ _ (Fin.succ_ne_zero i) (Fin.succ_ne_zero j) hT
              have hi : i.succ ≠ o := fun e => by rw [e] at h; omega
              have hj : j.succ ≠ o := fun e => by rw [e] at h; omega
              rw [map_smul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
                hL _ (fun e => hi (hXX _ _ e)) (hX _ _),
                hL _ (fun e => hX _ _ e.symm) (fun e => hj (hYY _ _ e))]
          · rintro g (rfl | ⟨o', ho', rfl⟩)
            · exact hfix L (fun i hi1 hi2 => hL i hi1 hi2) 0 (Or.inl rfl)
            · simp only [Finset.mem_erase] at ho'
              exact hfix L (fun i hi1 hi2 => hL i hi1 hi2) o' (Or.inr ⟨ho'.2, ho'.1⟩))
      have hsub : A.erase o ⊂ A := Finset.erase_ssubset hoA
      have := ih _ hsub (fun o' h => hA o' (Finset.mem_of_mem_erase h)) s' hq'
      rw [Finset.card_erase_of_mem hoA] at this
      have hpos : 0 < A.card := Finset.card_pos.mpr ⟨_, hoA⟩
      omega

/-- The products in `Q_8` of the elements `1, i, j, k, -1, -i, -j, -k`, by index. -/
def q8Mul : Fin 8 → Fin 8 → Fin 8 := ![![0, 1, 2, 3, 4, 5, 6, 7], ![1, 4, 3, 6, 5, 0, 7, 2], ![2, 7, 4, 1, 6, 3, 0, 5], ![3, 2, 5, 4, 7, 6, 1, 0], ![4, 5, 6, 7, 0, 1, 2, 3], ![5, 0, 7, 2, 1, 4, 3, 6], ![6, 3, 0, 5, 2, 7, 4, 1], ![7, 6, 1, 0, 3, 2, 5, 4]]

theorem q8Mul_spec : ∀ i j : Fin 8, QuaternionGroupAlgebra.element i * QuaternionGroupAlgebra.element j =
    QuaternionGroupAlgebra.element (q8Mul i j) := by decide

/-- A basis of `F[Q_8]` in characteristic two adapted to the powers of the radical:
`1`, `u = 1 + i`, `v = 1 + j`, `u^2`, `uv`, `u^3`, `v u^2`, and the sum of all elements, given by its
coordinates in the group basis. -/
def q8P : Matrix (Fin 8) (Fin 8) ℤ := ![![1, 0, 0, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 1, 0, 0, 0], ![1, 1, 1, 1, 0, 0, 0, 0], ![1, 1, 0, 0, 1, 1, 0, 0], ![1, 0, 1, 0, 1, 0, 1, 0], ![1, 1, 1, 1, 1, 1, 1, 1]]

/-- The coordinates in the adapted basis of the group elements, modulo `2`. -/
def q8S : Matrix (Fin 8) (Fin 8) ℤ := ![![1, 1, 1, 1, 1, 1, 1, 1], ![0, 1, 0, 1, 0, 1, 0, 1], ![0, 0, 1, 1, 0, 0, 1, 1], ![0, 0, 0, 0, 1, 1, 1, 1], ![0, 0, 0, 1, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 1, 0, 1], ![0, 0, 0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 0, 0, 0, 1]]

/-- The structure constants in the adapted basis, modulo `2`. -/
def q8T : Tensor 8 8 8 ℤ := ![![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1]],
    ![![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 1, 1, 1, 1], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1, 1, 1], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 1, 1], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]]]

/-- The level of each element of the adapted basis in the radical filtration. -/
def q8lev : Fin 8 → ℕ := ![0, 1, 1, 2, 2, 3, 3, 4]

theorem q8_change_mod : ∀ a b c : Fin 8,
    (∑ i, ∑ j, q8P a i * q8P b j * q8S c (q8Mul i j)) ≡ q8T a b c [ZMOD 2] := by
  decide +kernel


theorem main (R : Type) [Field R] [CharP R 2] :
    15 ≤ OpenTanuki.StraightLine.multiplicativeComplexity (OpenTanuki.bilinearPolynomials (Catalogue.quaternionGroupAlgebraMultiplication R)) := by
  classical
  have hb := multiplicativeComplexity_bilinearPolynomials_mul (QuaternionGroupAlgebra.basis R)
  change 15 ≤ StraightLine.multiplicativeComplexity
    (bilinearPolynomials (LinearMap.mul R (QuaternionGroupAlgebra R)))
  rw [hb]
  refine le_trans ?_ (quadraticComplexity_le_multiplicativeComplexity _)
  have hT : structureTensor (QuaternionGroupAlgebra.basis R) =
      fun i j o => if q8Mul i j = o then (1 : R) else 0 := by
    funext i j o
    rw [QuaternionGroupAlgebra.basis, structureTensor_monoidAlgebra]
    simp only [Tensor.groupAlgebra, Tensor.twistedGroup, QuaternionGroupAlgebra.order_symm_apply,
      q8Mul_spec, QuaternionGroupAlgebra.element_bijective.1.eq_iff]
  let PR : Matrix (Fin 8) (Fin 8) R := fun a i => ((q8P a i : ℤ) : R)
  let SR : Matrix (Fin 8) (Fin 8) R := fun c o => ((q8S c o : ℤ) : R)
  have htr : (structureTensor (QuaternionGroupAlgebra.basis R)).transform PR PR SR =
      fun a b c => ((q8T a b c : ℤ) : R) := by
    funext a b c
    rw [Tensor.transform_apply, hT]
    have hcol : ∀ i j : Fin 8, ∑ o, SR c o * (if q8Mul i j = o then (1 : R) else 0) =
        SR c (q8Mul i j) := by
      intro i j
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [hcol]
    have hcast : (∑ i, PR a i * ∑ j, PR b j * SR c (q8Mul i j)) =
        ((∑ i, ∑ j, q8P a i * q8P b j * q8S c (q8Mul i j) : ℤ) : R) := by
      simp only [PR, SR, Int.cast_sum, Int.cast_mul, Finset.mul_sum, mul_assoc]
    rw [hcast]
    exact (CharP.intCast_eq_intCast R 2).mpr (q8_change_mod a b c)
  refine le_trans ?_ (Tensor.quadraticComplexity_transform_le _ PR PR SR)
  rw [htr]
  have h0l : ∀ j o : Fin 8, ((q8T 0 j o : ℤ) : R) = if j = o then 1 else 0 := by
    have h : ∀ j o : Fin 8, q8T 0 j o = if j = o then 1 else 0 := by decide
    intro j o
    rw [h]
    split_ifs <;> simp
  have h0r : ∀ i o : Fin 8, i ≠ 0 → ((q8T i 0 o : ℤ) : R) = if i = o then 1 else 0 := by
    have h : ∀ i o : Fin 8, i ≠ 0 → q8T i 0 o = if i = o then 1 else 0 := by decide
    intro i o hi
    rw [h i o hi]
    split_ifs <;> simp
  have hlev : ∀ i j o : Fin 8, i ≠ 0 → j ≠ 0 → ((q8T i j o : ℤ) : R) ≠ 0 →
      q8lev i < q8lev o ∧ q8lev j < q8lev o := by
    have h : ∀ i j o : Fin 8, i ≠ 0 → j ≠ 0 → q8T i j o ≠ 0 →
        q8lev i < q8lev o ∧ q8lev j < q8lev o := by decide
    intro i j o hi hj hne
    exact h i j o hi hj (fun h0 => hne (by rw [h0, Int.cast_zero]))
  have hq := Nat.sInf_mem (Tensor.exists_quadraticWithin_bilinearPolynomial
    (fun a b c => ((q8T a b c : ℤ) : R) : Tensor 8 8 8 R))
  have hspan : StraightLine.QuadraticSpan
      (insert (Tensor.bilinearPolynomial (fun a b c => ((q8T a b c : ℤ) : R) : Tensor 8 8 8 R) 0)
        {g | ∃ o ∈ (Finset.univ.erase (0 : Fin 8)),
          g = Tensor.bilinearPolynomial (fun a b c => ((q8T a b c : ℤ) : R) : Tensor 8 8 8 R) o})
      (StraightLine.quadraticComplexity
        (Tensor.bilinearPolynomial (fun a b c => ((q8T a b c : ℤ) : R) : Tensor 8 8 8 R))) := by
    obtain ⟨a, b, ha, hb, hs⟩ := hq
    refine ⟨a, b, ha, hb, ?_⟩
    rintro g (rfl | ⟨o, -, rfl⟩)
    · exact hs 0
    · exact hs o
  have key := le_adapted (d := 7) (fun a b c => ((q8T a b c : ℤ) : R)) q8lev rfl h0l h0r hlev
    (Finset.univ.erase 0) (fun o ho => (Finset.mem_erase.mp ho).1) _ hspan
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at key
  omega

end QuaternionGroupAlgebra.R022345