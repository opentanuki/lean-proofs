import Catalogue.IncidenceAlgebrasPreorders
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Mathlib.Basic.Complex.Basic
import OpenTanuki.Catalogue.Rosowski
import OpenTanuki.Complexity.Taylor
import Catalogue.RankHelpers.IncidenceAlgebrasPreorders

namespace IncidenceAlgebrasPreorders.R004350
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

/-- The entry `(i, k)` of the product of two elements of the incidence algebra of `P`, whose
entries are the variables `x i j` and `y j k`. -/
noncomputable def incEnt {F : Type*} [Field F] {N M : ℕ} (P : Fin N → Fin N → Prop) [DecidableRel P]
    (x y : Fin N → Fin N → Fin M) (i k : Fin N) : MvPolynomial (Fin M) F :=
  ∑ j ∈ Finset.univ.filter (fun j => P i j ∧ P j k), MvPolynomial.X (x i j) * MvPolynomial.X (y j k)

/-- The number of elements of the interval `[i, k]`. -/
def incSize {N : ℕ} (P : Fin N → Fin N → Prop) [DecidableRel P] (i k : Fin N) : ℕ :=
  (Finset.univ.filter (fun j => P i j ∧ P j k)).card

theorem incSize_lt_right {N : ℕ} (P : Fin N → Fin N → Prop) [DecidableRel P]
    (hrefl : ∀ i, P i i) (htrans : ∀ i j k, P i j → P j k → P i k)
    (hanti : ∀ i j, P i j → P j i → i = j) {i k l : Fin N} (hik : P i k) (hkl : P k l)
    (hne : k ≠ l) : incSize P i k < incSize P i l := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨l, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨htrans _ _ _ hik hkl, hrefl l⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      intro _ hlk
      exact hne (hanti _ _ hkl hlk)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨hj.1, htrans _ _ _ hj.2 hkl⟩

theorem incSize_lt_left {N : ℕ} (P : Fin N → Fin N → Prop) [DecidableRel P]
    (hrefl : ∀ i, P i i) (htrans : ∀ i j k, P i j → P j k → P i k)
    (hanti : ∀ i j, P i j → P j i → i = j) {h i k : Fin N} (hhi : P h i) (hik : P i k)
    (hne : h ≠ i) : incSize P i k < incSize P h k := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨h, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hrefl h, htrans _ _ _ hhi hik⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      intro hih _
      exact hne (hanti _ _ hhi hih)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨htrans _ _ _ hhi hj.1, hj.2⟩

theorem incEnt_diag {F : Type*} [Field F] {N M : ℕ} (P : Fin N → Fin N → Prop) [DecidableRel P]
    (hrefl : ∀ i, P i i) (hanti : ∀ i j, P i j → P j i → i = j) (x y : Fin N → Fin N → Fin M)
    (i : Fin N) :
    incEnt (F := F) P x y i i = MvPolynomial.X (x i i) * MvPolynomial.X (y i i) := by
  have : Finset.univ.filter (fun j => P i j ∧ P j i) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; exact (hanti _ _ h1 h2).symm
    · rintro rfl; exact ⟨hrefl j, hrefl j⟩
  simp only [incEnt, this, Finset.sum_singleton]

/-- Every quadratic algorithm for the entries of the product of two elements of the incidence
algebra of a finite partial order uses `2 s + N` products, where `s` counts the strict pairs: the
entry `(i, k)` of a largest interval loses two products when `x_ik` and `y_ik` are eliminated,
and each diagonal entry `x_ii y_ii` loses one. -/
theorem le_incidence {F : Type*} [Field F] {N M : ℕ} (P : Fin N → Fin N → Prop) [DecidableRel P]
    (hrefl : ∀ i, P i i) (htrans : ∀ i j k, P i j → P j k → P i k)
    (hanti : ∀ i j, P i j → P j i → i = j) (x y : Fin N → Fin N → Fin M)
    (hx : ∀ i j i' j', P i j → P i' j' → x i j = x i' j' → i = i' ∧ j = j')
    (hy : ∀ i j i' j', P i j → P i' j' → y i j = y i' j' → i = i' ∧ j = j')
    (hxy : ∀ i j i' j', P i j → P i' j' → x i j ≠ y i' j') :
    ∀ (A : Finset (Fin N × Fin N)), (∀ q ∈ A, P q.1 q.2 ∧ q.1 ≠ q.2) →
    ∀ (D : Finset (Fin N)) (s : ℕ), StraightLine.QuadraticSpan
      ({g | ∃ i ∈ D, g = incEnt (F := F) P x y i i} ∪
        {g | ∃ q ∈ A, g = incEnt (F := F) P x y q.1 q.2}) s →
      2 * A.card + D.card ≤ s := by
  classical
  intro A
  induction A using Finset.strongInduction with
  | H A ih =>
    intro hA D s hq
    by_cases hAe : A = ∅
    · subst hAe
      simp only [Finset.card_empty, mul_zero, zero_add]
      clear ih hA
      induction D using Finset.induction_on generalizing s with
      | empty => simp
      | insert i D hiD ihD =>
        have hset : ({g | ∃ i' ∈ insert i D, g = incEnt (F := F) P x y i' i'} ∪
            {g | ∃ q ∈ (∅ : Finset (Fin N × Fin N)), g = incEnt (F := F) P x y q.1 q.2}) =
            insert (incEnt (F := F) P x y i i)
              ({g | ∃ i' ∈ D, g = incEnt (F := F) P x y i' i'} ∪
                {g | ∃ q ∈ (∅ : Finset (Fin N × Fin N)), g = incEnt (F := F) P x y q.1 q.2}) := by
          ext g
          simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_insert, Set.mem_insert_iff,
            Finset.notMem_empty, false_and, exists_false, or_false]
          constructor
          · rintro ⟨i', rfl | hi', rfl⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨i', hi', rfl⟩
          · rintro (rfl | ⟨i', hi', rfl⟩)
            · exact ⟨i, Or.inl rfl, rfl⟩
            · exact ⟨i', Or.inr hi', rfl⟩
        rw [hset] at hq
        obtain ⟨s', rfl, hq'⟩ := quadraticSpan_drop_one hq (y i i) (by
            rw [incEnt_diag P hrefl hanti, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
              Function.update_self, mul_zero]
            exact (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)).symm)
          (by
            rintro L hL g (⟨i', hi', rfl⟩ | ⟨q, hq, _⟩)
            · rw [incEnt_diag P hrefl hanti, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
                hL _ (hxy _ _ _ _ (hrefl i') (hrefl i)), hL _ (fun h => by
                  have := hy _ _ _ _ (hrefl i') (hrefl i) h
                  exact hiD (this.1 ▸ hi'))]
            · exact absurd hq (Finset.notMem_empty q))
        have := ihD s' hq'
        rw [Finset.card_insert_of_notMem hiD]
        omega
    · obtain ⟨q, hqA, hmax⟩ := Finset.exists_max_image A (fun q => incSize P q.1 q.2)
        (Finset.nonempty_iff_ne_empty.mpr hAe)
      obtain ⟨i, k⟩ := q
      obtain ⟨hik, hne⟩ := hA _ hqA
      simp only at hik hne
      have hset : ({g | ∃ i' ∈ D, g = incEnt (F := F) P x y i' i'} ∪
          {g | ∃ q ∈ A, g = incEnt (F := F) P x y q.1 q.2}) =
          insert (incEnt (F := F) P x y i k)
            ({g | ∃ i' ∈ D, g = incEnt (F := F) P x y i' i'} ∪
              {g | ∃ q ∈ A.erase (i, k), g = incEnt (F := F) P x y q.1 q.2}) := by
        ext g
        simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Finset.mem_erase]
        constructor
        · rintro (h | ⟨q, hq, rfl⟩)
          · exact Or.inr (Or.inl h)
          · by_cases hqe : q = (i, k)
            · exact Or.inl (by rw [hqe])
            · exact Or.inr (Or.inr ⟨q, ⟨hqe, hq⟩, rfl⟩)
        · rintro (rfl | h | ⟨q, ⟨_, hq⟩, rfl⟩)
          · exact Or.inr ⟨(i, k), hqA, rfl⟩
          · exact Or.inl h
          · exact Or.inr ⟨q, hq, rfl⟩
      rw [hset] at hq
      have hik' : i ∈ Finset.univ.filter (fun j => P i j ∧ P j k) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hrefl i, hik⟩
      have hkk' : k ∈ (Finset.univ.filter (fun j => P i j ∧ P j k)).erase i := by
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => hne h.symm, hik, hrefl k⟩
      have hsplit : incEnt (F := F) P x y i k =
          MvPolynomial.X (x i i) * MvPolynomial.X (y i k) +
            (1 : F) • (MvPolynomial.X (x i k) * MvPolynomial.X (y k k)) +
            ∑ j ∈ ((Finset.univ.filter (fun j => P i j ∧ P j k)).erase i).erase k,
              MvPolynomial.X (x i j) * MvPolynomial.X (y j k) := by
        unfold incEnt
        rw [← Finset.add_sum_erase _ _ hik', ← Finset.add_sum_erase _ _ hkk', one_smul, add_assoc]
      obtain ⟨s', rfl, hq'⟩ := quadraticSpan_drop_two hq (x i k) (y i k) (x i i) (y k k)
        (hxy _ _ _ _ hik hik)
        (fun h => hne (hx _ _ _ _ (hrefl i) hik h).2)
        (hxy _ _ _ _ (hrefl i) hik)
        (fun h => hxy _ _ _ _ hik (hrefl k) h.symm)
        (fun h => hne (hy _ _ _ _ (hrefl k) hik h).1.symm)
        (hxy _ _ _ _ (hrefl i) (hrefl k))
        (1 : F) one_ne_zero _ hsplit (by
          intro L hL
          refine ⟨?_, ?_⟩
          · rw [map_sum]
            refine Finset.sum_congr rfl fun j hj => ?_
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            obtain ⟨hjk, hji, hij, hjk'⟩ := hj
            rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
              hL _ (fun h => hjk (hx _ _ _ _ hij hik h).2) (hxy _ _ _ _ hij hik),
              hL _ (fun h => hxy _ _ _ _ hik hjk' h.symm)
                (fun h => hji (hy _ _ _ _ hjk' hik h).1)]
          · rintro g (⟨i', hi', rfl⟩ | ⟨⟨i', k'⟩, hq', rfl⟩)
            · rw [incEnt_diag P hrefl hanti, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
                hL _ (fun h => by
                  obtain ⟨h1, h2⟩ := hx _ _ _ _ (hrefl i') hik h
                  exact hne (h1.symm.trans h2)) (hxy _ _ _ _ (hrefl i') hik),
                hL _ (fun h => hxy _ _ _ _ hik (hrefl i') h.symm) (fun h => by
                  have := hy _ _ _ _ (hrefl i') hik h
                  exact hne (this.1.symm.trans this.2))]
            · simp only [Finset.mem_erase] at hq'
              obtain ⟨hqne, hqA'⟩ := hq'
              obtain ⟨hik'', hne'⟩ := hA _ hqA'
              simp only at hik'' hne'
              unfold incEnt
              rw [map_sum]
              refine Finset.sum_congr rfl fun j hj => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              have hm := hmax _ hqA'
              simp only at hm
              rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
              congr 1
              · apply hL
                · intro h
                  obtain ⟨h1, h2⟩ := hx _ _ _ _ hj.1 hik h
                  have hkk' : P k k' := h2 ▸ hj.2
                  by_cases hkk : k = k'
                  · exact hqne (by rw [h1, hkk])
                  · have hlt := incSize_lt_right P hrefl htrans hanti hik hkk' hkk
                    rw [h1] at hm
                    omega
                · exact hxy _ _ _ _ hj.1 hik
              · apply hL
                · exact fun h => hxy _ _ _ _ hik hj.2 h.symm
                · intro h
                  obtain ⟨h1, h2⟩ := hy _ _ _ _ hj.2 hik h
                  have hii' : P i' i := h1 ▸ hj.1
                  by_cases hii : i' = i
                  · exact hqne (by rw [hii, h2])
                  · have hlt := incSize_lt_left P hrefl htrans hanti hii' hik hii
                    rw [h2] at hm
                    omega)
      have hsub : A.erase (i, k) ⊂ A := Finset.erase_ssubset hqA
      have := ih _ hsub (fun q hq => hA q (Finset.mem_of_mem_erase hq)) D s' hq'
      rw [Finset.card_erase_of_mem hqA] at this
      have hpos : 0 < A.card := Finset.card_pos.mpr ⟨_, hqA⟩
      omega

theorem get_pairIndex {N : ℕ} {P : Fin N → Fin N → Prop} [DecidableRel P] {i j : Fin N}
    (h : P i j) : (IncidenceAlgebrasPreorders.pairs N P).get (IncidenceAlgebrasPreorders.pairIndex h) =
      (i, j) := by
  simp only [IncidenceAlgebrasPreorders.pairIndex, List.get_eq_getElem]
  exact List.getElem_idxOf _

/-- The coordinate `x_ij` of the first input, for `i ⪯ j`. -/
noncomputable def incX {N : ℕ} (P : Fin N → Fin N → Prop) [DecidableRel P]
    (hL : 0 < (IncidenceAlgebrasPreorders.pairs N P).length) (i j : Fin N) :
    Fin ((IncidenceAlgebrasPreorders.pairs N P).length + (IncidenceAlgebrasPreorders.pairs N P).length) :=
  if h : P i j then Fin.castAdd _ (IncidenceAlgebrasPreorders.pairIndex h) else ⟨0, by omega⟩

/-- The coordinate `y_jk` of the second input, for `j ⪯ k`. -/
noncomputable def incY {N : ℕ} (P : Fin N → Fin N → Prop) [DecidableRel P]
    (hL : 0 < (IncidenceAlgebrasPreorders.pairs N P).length) (j k : Fin N) :
    Fin ((IncidenceAlgebrasPreorders.pairs N P).length + (IncidenceAlgebrasPreorders.pairs N P).length) :=
  if h : P j k then Fin.natAdd _ (IncidenceAlgebrasPreorders.pairIndex h) else ⟨0, by omega⟩

/-- The output of index `(i, k)` of the multiplication tensor of the incidence algebra is the entry
`(i, k)` of the product. -/
theorem bilinearPolynomial_incidence {N : ℕ} (P : Fin N → Fin N → Prop) [DecidableRel P]
    (hrefl : ∀ i, P i i) (htrans : ∀ i j k, P i j → P j k → P i k)
    (hL : 0 < (IncidenceAlgebrasPreorders.pairs N P).length) (i k : Fin N) (hik : P i k) :
    (structureTensor (IncidenceAlgebrasPreorders.basis N P hrefl htrans ℂ)).bilinearPolynomial
      (IncidenceAlgebrasPreorders.pairIndex hik) = incEnt P (incX P hL) (incY P hL) i k := by
  classical
  have : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective
  apply MvPolynomial.funext
  intro v
  set X : Fin (IncidenceAlgebrasPreorders.pairs N P).length → ℂ := fun c => v (Fin.castAdd _ c)
  set Y : Fin (IncidenceAlgebrasPreorders.pairs N P).length → ℂ := fun c => v (Fin.natAdd _ c)
  set XX := (IncidenceAlgebrasPreorders.basis N P hrefl htrans ℂ).equivFun.symm X
  set YY := (IncidenceAlgebrasPreorders.basis N P hrefl htrans ℂ).equivFun.symm Y
  have hrepr : ∀ (z : IncidenceAlgebrasPreorders N P hrefl htrans ℂ) (c),
      (IncidenceAlgebrasPreorders.basis N P hrefl htrans ℂ).repr z c =
        (z : Matrix (Fin N) (Fin N) ℂ) ((IncidenceAlgebrasPreorders.pairs N P).get c).1
          ((IncidenceAlgebrasPreorders.pairs N P).get c).2 := by
    intro z c
    rw [IncidenceAlgebrasPreorders.basis, Module.Basis.ofEquivFun_repr_apply]
    rfl
  have hXX : ∀ a b : Fin N, (XX : Matrix (Fin N) (Fin N) ℂ) a b =
      if h : P a b then X (IncidenceAlgebrasPreorders.pairIndex h) else 0 := by
    intro a b
    simp only [XX, IncidenceAlgebrasPreorders.basis, Module.Basis.equivFun_ofEquivFun]
    rfl
  have hYY : ∀ a b : Fin N, (YY : Matrix (Fin N) (Fin N) ℂ) a b =
      if h : P a b then Y (IncidenceAlgebrasPreorders.pairIndex h) else 0 := by
    intro a b
    simp only [YY, IncidenceAlgebrasPreorders.basis, Module.Basis.equivFun_ofEquivFun]
    rfl
  have hlhs : MvPolynomial.eval v ((structureTensor
      (IncidenceAlgebrasPreorders.basis N P hrefl htrans ℂ)).bilinearPolynomial
        (IncidenceAlgebrasPreorders.pairIndex hik)) =
      (IncidenceAlgebrasPreorders.basis N P hrefl htrans ℂ).repr (XX * YY)
        (IncidenceAlgebrasPreorders.pairIndex hik) := by
    rw [Tensor.bilinearPolynomial_eq_sum]
    simp only [map_sum, map_mul, MvPolynomial.smul_eval, MvPolynomial.eval_X]
    have hprod : XX * YY = ∑ a, ∑ b, (X a * Y b) •
        ((IncidenceAlgebrasPreorders.basis N P hrefl htrans ℂ) a *
          (IncidenceAlgebrasPreorders.basis N P hrefl htrans ℂ) b) := by
      simp only [XX, YY, Module.Basis.equivFun_symm_apply, Finset.sum_mul, Finset.mul_sum,
        smul_mul_smul_comm]
      rw [Finset.sum_comm]
    rw [hprod]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul, structureTensor, bilinearTensor, LinearMap.mul_apply']
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [X, Y]
    ring
  rw [hlhs, hrepr, get_pairIndex, Subalgebra.coe_mul, Matrix.mul_apply]
  simp only [hXX, hYY]
  unfold incEnt
  simp only [map_sum, map_mul, MvPolynomial.eval_X]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : P i j <;> by_cases h2 : P j k <;> simp [h1, h2, incX, incY, X, Y]


theorem main (n : ℕ) (h_n : 2 ≤ n) :
    (2 * 3 ^ n - 2 ^ n) ≤ OpenTanuki.StraightLine.multiplicativeComplexity (OpenTanuki.bilinearPolynomials (Catalogue.booleanLatticeIncidenceMultiplication n ℂ)) := by
  classical
  have _ := h_n
  have hrefl := IncidenceAlgebrasPreorders.subsetRel_refl n
  have htrans := IncidenceAlgebrasPreorders.subsetRel_trans n
  have hanti : ∀ S T, IncidenceAlgebrasPreorders.subsetRel n S T →
      IncidenceAlgebrasPreorders.subsetRel n T S → S = T := by
    intro S T h1 h2
    unfold IncidenceAlgebrasPreorders.subsetRel at h1 h2
    apply Fin.ext
    rw [← h2, Nat.lor_comm, h1]
  have hlen := Phase1.IncidenceAlgebrasPreorders.length_pairs_subsetRel n
  have hL : 0 < (IncidenceAlgebrasPreorders.pairs (2 ^ n)
      (IncidenceAlgebrasPreorders.subsetRel n)).length := by
    rw [hlen]; positivity
  have hb := multiplicativeComplexity_bilinearPolynomials_mul
    (IncidenceAlgebrasPreorders.basis (2 ^ n) (IncidenceAlgebrasPreorders.subsetRel n) hrefl htrans ℂ)
  change _ ≤ StraightLine.multiplicativeComplexity (bilinearPolynomials (LinearMap.mul ℂ
    (IncidenceAlgebrasPreorders (2 ^ n) (IncidenceAlgebrasPreorders.subsetRel n) hrefl htrans ℂ)))
  rw [hb]
  refine le_trans ?_ (quadraticComplexity_le_multiplicativeComplexity _)
  have hq := Nat.sInf_mem (Tensor.exists_quadraticWithin_bilinearPolynomial (structureTensor
    (IncidenceAlgebrasPreorders.basis (2 ^ n) (IncidenceAlgebrasPreorders.subsetRel n) hrefl htrans ℂ)))
  set Strict := Finset.univ.filter (fun q : Fin (2 ^ n) × Fin (2 ^ n) =>
    IncidenceAlgebrasPreorders.subsetRel n q.1 q.2 ∧ q.1 ≠ q.2) with hStrict
  have hspan : StraightLine.QuadraticSpan
      ({g | ∃ i ∈ (Finset.univ : Finset (Fin (2 ^ n))), g = incEnt (F := ℂ)
          (IncidenceAlgebrasPreorders.subsetRel n) (incX _ hL) (incY _ hL) i i} ∪
        {g | ∃ q ∈ Strict, g = incEnt (F := ℂ) (IncidenceAlgebrasPreorders.subsetRel n)
          (incX _ hL) (incY _ hL) q.1 q.2})
      (StraightLine.quadraticComplexity (structureTensor (IncidenceAlgebrasPreorders.basis (2 ^ n)
        (IncidenceAlgebrasPreorders.subsetRel n) hrefl htrans ℂ)).bilinearPolynomial) := by
    obtain ⟨a, b, ha, hb, hs⟩ := hq
    refine ⟨a, b, ha, hb, ?_⟩
    rintro g (⟨i, -, rfl⟩ | ⟨q, hq, rfl⟩)
    · have h := hs (IncidenceAlgebrasPreorders.pairIndex (hrefl i))
      rwa [bilinearPolynomial_incidence _ hrefl htrans hL] at h
    · simp only [hStrict, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have h := hs (IncidenceAlgebrasPreorders.pairIndex hq.1)
      rwa [bilinearPolynomial_incidence _ hrefl htrans hL] at h
  have hx : ∀ i j i' j', IncidenceAlgebrasPreorders.subsetRel n i j →
      IncidenceAlgebrasPreorders.subsetRel n i' j' → incX _ hL i j = incX _ hL i' j' →
        i = i' ∧ j = j' := by
    intro i j i' j' h h' he
    simp only [incX, h, h', dite_true] at he
    have he' := congrArg (IncidenceAlgebrasPreorders.pairs (2 ^ n)
      (IncidenceAlgebrasPreorders.subsetRel n)).get (Fin.castAdd_injective _ _ he)
    rw [get_pairIndex, get_pairIndex, Prod.mk.injEq] at he'
    exact he'
  have hy : ∀ i j i' j', IncidenceAlgebrasPreorders.subsetRel n i j →
      IncidenceAlgebrasPreorders.subsetRel n i' j' → incY _ hL i j = incY _ hL i' j' →
        i = i' ∧ j = j' := by
    intro i j i' j' h h' he
    simp only [incY, h, h', dite_true] at he
    have he' := congrArg (IncidenceAlgebrasPreorders.pairs (2 ^ n)
      (IncidenceAlgebrasPreorders.subsetRel n)).get (Fin.natAdd_injective _ _ he)
    rw [get_pairIndex, get_pairIndex, Prod.mk.injEq] at he'
    exact he'
  have hxy : ∀ i j i' j', IncidenceAlgebrasPreorders.subsetRel n i j →
      IncidenceAlgebrasPreorders.subsetRel n i' j' → incX _ hL i j ≠ incY _ hL i' j' := by
    intro i j i' j' h h' he
    simp only [incX, incY, h, h', dite_true] at he
    have := congrArg Fin.val he
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    have := (IncidenceAlgebrasPreorders.pairIndex h).isLt
    omega
  have key := le_incidence (F := ℂ) _ hrefl htrans hanti _ _ hx hy hxy Strict
    (fun q hq => by simpa [hStrict] using hq) Finset.univ _ hspan
  have hdiag : (Finset.univ.filter fun p : Fin (2 ^ n) × Fin (2 ^ n) =>
      IncidenceAlgebrasPreorders.subsetRel n p.1 p.2).filter (fun q => ¬q.1 ≠ q.2) =
      Finset.univ.image (fun i : Fin (2 ^ n) => (i, i)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Finset.mem_image,
      Prod.mk.injEq]
    constructor
    · rintro ⟨-, rfl⟩; exact ⟨a, rfl, rfl⟩
    · rintro ⟨c, rfl, rfl⟩; exact ⟨hrefl c, rfl⟩
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun p : Fin (2 ^ n) × Fin (2 ^ n) =>
      IncidenceAlgebrasPreorders.subsetRel n p.1 p.2) (fun q => q.1 ≠ q.2)
  rw [hdiag, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.injEq _ _ _ _).mp h |>.1),
    Finset.card_univ, Fintype.card_fin, Finset.filter_filter,
    ← Phase1.IncidenceAlgebrasPreorders.length_pairs, hlen] at hsplit
  have hcard : Strict.card + 2 ^ n = 3 ^ n := hsplit
  rw [Finset.card_univ, Fintype.card_fin] at key
  omega

end IncidenceAlgebrasPreorders.R004350