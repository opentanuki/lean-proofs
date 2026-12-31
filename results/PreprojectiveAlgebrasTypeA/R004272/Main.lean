import Catalogue.PreprojectiveAlgebrasTypeA
import OpenTanuki.Bilinear.Quantities
import Mathlib.Basic.Complex.Basic
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.Rosowski
import OpenTanuki.Complexity.Taylor

namespace PreprojectiveAlgebrasTypeA.R004272
open OpenTanuki Catalogue MvPolynomial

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

/-- The integer structure constants of `Π(A_3)`: `1` when the class of paths `c` is the product of
the classes `a` and `b`. -/
def ppTable : Tensor 10 10 10 ℤ := fun a b c =>
  if PreprojectiveAlgebrasTypeA.IsProduct (PreprojectiveAlgebrasTypeA.indexEquiv 3 a)
    (PreprojectiveAlgebrasTypeA.indexEquiv 3 b) (PreprojectiveAlgebrasTypeA.indexEquiv 3 c)
  then 1 else 0

theorem tensor_cast : (PreprojectiveAlgebrasTypeA.tensor 3 ℂ : Tensor 10 10 10 ℂ) =
    fun a b c => ((ppTable a b c : ℤ) : ℂ) := by
  funext a b c
  simp only [PreprojectiveAlgebrasTypeA.tensor, HopfQuiverLocal.numbered,
    HopfQuiverLocal.relTensor, ppTable]
  split_ifs <;> simp

/-- The ten outputs of multiplication in `Π(A_3)` in the basis of classes of paths, with the
coordinates of the first input at `0, …, 9` and those of the second at `10, …, 19`. -/
noncomputable def ppOut : Fin 10 → MvPolynomial (Fin 20) ℂ := ![
X (0 : Fin 20) * X (10 : Fin 20),
  X (0 : Fin 20) * X (11 : Fin 20) + X (1 : Fin 20) * X (14 : Fin 20),
  X (0 : Fin 20) * X (12 : Fin 20) + X (1 : Fin 20) * X (15 : Fin 20) + X (2 : Fin 20) * X (18 : Fin 20),
  X (3 : Fin 20) * X (10 : Fin 20) + X (4 : Fin 20) * X (13 : Fin 20),
  X (4 : Fin 20) * X (14 : Fin 20),
  X (4 : Fin 20) * X (15 : Fin 20) + X (5 : Fin 20) * X (18 : Fin 20),
  X (6 : Fin 20) * X (10 : Fin 20) + X (7 : Fin 20) * X (13 : Fin 20) + X (8 : Fin 20) * X (16 : Fin 20),
  X (7 : Fin 20) * X (14 : Fin 20) + X (8 : Fin 20) * X (17 : Fin 20),
  X (8 : Fin 20) * X (18 : Fin 20),
  X (3 : Fin 20) * X (11 : Fin 20) + X (4 : Fin 20) * X (19 : Fin 20) + X (5 : Fin 20) * X (17 : Fin 20) + X (9 : Fin 20) * X (14 : Fin 20)]

/-- The outputs of the multiplication tensor of `Π(A_3)`. -/
theorem bp_pp (k : Fin 10) : Tensor.bilinearPolynomial
    (fun a b c => ((ppTable a b c : ℤ) : ℂ) : Tensor 10 10 10 ℂ) k = ppOut k := by
  rw [Tensor.bilinearPolynomial_eq_sum]
  fin_cases k <;> simp (config := {decide := true}) [Fin.sum_univ_succ, ppTable, ppOut] <;> ring


-- one list of simp arguments serves every elimination step
set_option linter.unusedSimpArgs false in
theorem main  :
    17 ≤ OpenTanuki.StraightLine.multiplicativeComplexity (OpenTanuki.bilinearPolynomials (Catalogue.preprojectiveTypeAMultiplication 3 ℂ)) := by
  have hb : StraightLine.multiplicativeComplexity
      (bilinearPolynomials (preprojectiveTypeAMultiplication 3 ℂ)) =
      StraightLine.multiplicativeComplexity
        (PreprojectiveAlgebrasTypeA.tensor 3 ℂ).bilinearPolynomial :=
    Phase1.multiplicativeComplexity_bilinearPolynomials_structAlg _
  rw [hb]
  show 17 ≤ StraightLine.multiplicativeComplexity (Tensor.bilinearPolynomial
    (PreprojectiveAlgebrasTypeA.tensor 3 ℂ : Tensor 10 10 10 ℂ))
  rw [tensor_cast]
  refine le_trans ?_ (quadraticComplexity_le_multiplicativeComplexity _)
  set c := StraightLine.quadraticComplexity (Tensor.bilinearPolynomial
    (fun a b c => ((ppTable a b c : ℤ) : ℂ) : Tensor 10 10 10 ℂ)) with hc
  have hq0 : StraightLine.QuadraticWithin (Tensor.bilinearPolynomial
      (fun a b c => ((ppTable a b c : ℤ) : ℂ) : Tensor 10 10 10 ℂ)) c :=
    Nat.sInf_mem (Tensor.exists_quadraticWithin_bilinearPolynomial _)
  have hq : StraightLine.QuadraticWithin ppOut c := by
    obtain ⟨a, b, ha, hb, hs⟩ := hq0
    exact ⟨a, b, ha, hb, fun k => (bp_pp k) ▸ hs k⟩
  · clear_value c
    have h0 : StraightLine.QuadraticSpan ({ppOut 2, ppOut 6, ppOut 9, ppOut 1, ppOut 3, ppOut 5, ppOut 7, ppOut 0, ppOut 4, ppOut 8} : Set (MvPolynomial (Fin 20) ℂ)) c := by
      obtain ⟨a, b, ha, hb, hs⟩ := hq
      refine ⟨a, b, ha, hb, ?_⟩
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hs _
    obtain ⟨s1, hs1, h1⟩ := quadraticSpan_drop_two h0 (2 : Fin 20) (12 : Fin 20)
      (0 : Fin 20) (18 : Fin 20) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (1 : ℂ) one_ne_zero (X (1 : Fin 20) * X (15 : Fin 20) : MvPolynomial (Fin 20) ℂ)
      (by simp only [ppOut, Matrix.cons_val, one_smul]; ring) (by
        intro L hL
        have e0 : L (0 : Fin 20) = X (0 : Fin 20) := hL _ (by decide) (by decide)
        have e1 : L (1 : Fin 20) = X (1 : Fin 20) := hL _ (by decide) (by decide)
        have e3 : L (3 : Fin 20) = X (3 : Fin 20) := hL _ (by decide) (by decide)
        have e4 : L (4 : Fin 20) = X (4 : Fin 20) := hL _ (by decide) (by decide)
        have e5 : L (5 : Fin 20) = X (5 : Fin 20) := hL _ (by decide) (by decide)
        have e6 : L (6 : Fin 20) = X (6 : Fin 20) := hL _ (by decide) (by decide)
        have e7 : L (7 : Fin 20) = X (7 : Fin 20) := hL _ (by decide) (by decide)
        have e8 : L (8 : Fin 20) = X (8 : Fin 20) := hL _ (by decide) (by decide)
        have e9 : L (9 : Fin 20) = X (9 : Fin 20) := hL _ (by decide) (by decide)
        have e10 : L (10 : Fin 20) = X (10 : Fin 20) := hL _ (by decide) (by decide)
        have e11 : L (11 : Fin 20) = X (11 : Fin 20) := hL _ (by decide) (by decide)
        have e13 : L (13 : Fin 20) = X (13 : Fin 20) := hL _ (by decide) (by decide)
        have e14 : L (14 : Fin 20) = X (14 : Fin 20) := hL _ (by decide) (by decide)
        have e15 : L (15 : Fin 20) = X (15 : Fin 20) := hL _ (by decide) (by decide)
        have e16 : L (16 : Fin 20) = X (16 : Fin 20) := hL _ (by decide) (by decide)
        have e17 : L (17 : Fin 20) = X (17 : Fin 20) := hL _ (by decide) (by decide)
        have e18 : L (18 : Fin 20) = X (18 : Fin 20) := hL _ (by decide) (by decide)
        have e19 : L (19 : Fin 20) = X (19 : Fin 20) := hL _ (by decide) (by decide)
        refine ⟨by simp [e0, e1, e3, e4, e5, e6, e7, e8, e9, e10, e11, e13, e14, e15, e16, e17, e18, e19], ?_⟩
        intro g hg
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ppOut, e0, e1, e3, e4, e5, e6, e7, e8, e9, e10, e11, e13, e14, e15, e16, e17, e18, e19])
    obtain ⟨s2, hs2, h2⟩ := quadraticSpan_drop_two h1 (6 : Fin 20) (16 : Fin 20)
      (8 : Fin 20) (10 : Fin 20) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (1 : ℂ) one_ne_zero (X (7 : Fin 20) * X (13 : Fin 20) : MvPolynomial (Fin 20) ℂ)
      (by simp only [ppOut, Matrix.cons_val, one_smul]; ring) (by
        intro L hL
        have e0 : L (0 : Fin 20) = X (0 : Fin 20) := hL _ (by decide) (by decide)
        have e1 : L (1 : Fin 20) = X (1 : Fin 20) := hL _ (by decide) (by decide)
        have e3 : L (3 : Fin 20) = X (3 : Fin 20) := hL _ (by decide) (by decide)
        have e4 : L (4 : Fin 20) = X (4 : Fin 20) := hL _ (by decide) (by decide)
        have e5 : L (5 : Fin 20) = X (5 : Fin 20) := hL _ (by decide) (by decide)
        have e7 : L (7 : Fin 20) = X (7 : Fin 20) := hL _ (by decide) (by decide)
        have e8 : L (8 : Fin 20) = X (8 : Fin 20) := hL _ (by decide) (by decide)
        have e9 : L (9 : Fin 20) = X (9 : Fin 20) := hL _ (by decide) (by decide)
        have e10 : L (10 : Fin 20) = X (10 : Fin 20) := hL _ (by decide) (by decide)
        have e11 : L (11 : Fin 20) = X (11 : Fin 20) := hL _ (by decide) (by decide)
        have e13 : L (13 : Fin 20) = X (13 : Fin 20) := hL _ (by decide) (by decide)
        have e14 : L (14 : Fin 20) = X (14 : Fin 20) := hL _ (by decide) (by decide)
        have e15 : L (15 : Fin 20) = X (15 : Fin 20) := hL _ (by decide) (by decide)
        have e17 : L (17 : Fin 20) = X (17 : Fin 20) := hL _ (by decide) (by decide)
        have e18 : L (18 : Fin 20) = X (18 : Fin 20) := hL _ (by decide) (by decide)
        have e19 : L (19 : Fin 20) = X (19 : Fin 20) := hL _ (by decide) (by decide)
        refine ⟨by simp [e0, e1, e3, e4, e5, e7, e8, e9, e10, e11, e13, e14, e15, e17, e18, e19], ?_⟩
        intro g hg
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ppOut, e0, e1, e3, e4, e5, e7, e8, e9, e10, e11, e13, e14, e15, e17, e18, e19])
    obtain ⟨s3, hs3, h3⟩ := quadraticSpan_drop_two h2 (9 : Fin 20) (19 : Fin 20)
      (4 : Fin 20) (14 : Fin 20) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (1 : ℂ) one_ne_zero (X (3 : Fin 20) * X (11 : Fin 20) + X (5 : Fin 20) * X (17 : Fin 20) : MvPolynomial (Fin 20) ℂ)
      (by simp only [ppOut, Matrix.cons_val, one_smul]; ring) (by
        intro L hL
        have e0 : L (0 : Fin 20) = X (0 : Fin 20) := hL _ (by decide) (by decide)
        have e1 : L (1 : Fin 20) = X (1 : Fin 20) := hL _ (by decide) (by decide)
        have e3 : L (3 : Fin 20) = X (3 : Fin 20) := hL _ (by decide) (by decide)
        have e4 : L (4 : Fin 20) = X (4 : Fin 20) := hL _ (by decide) (by decide)
        have e5 : L (5 : Fin 20) = X (5 : Fin 20) := hL _ (by decide) (by decide)
        have e7 : L (7 : Fin 20) = X (7 : Fin 20) := hL _ (by decide) (by decide)
        have e8 : L (8 : Fin 20) = X (8 : Fin 20) := hL _ (by decide) (by decide)
        have e10 : L (10 : Fin 20) = X (10 : Fin 20) := hL _ (by decide) (by decide)
        have e11 : L (11 : Fin 20) = X (11 : Fin 20) := hL _ (by decide) (by decide)
        have e13 : L (13 : Fin 20) = X (13 : Fin 20) := hL _ (by decide) (by decide)
        have e14 : L (14 : Fin 20) = X (14 : Fin 20) := hL _ (by decide) (by decide)
        have e15 : L (15 : Fin 20) = X (15 : Fin 20) := hL _ (by decide) (by decide)
        have e17 : L (17 : Fin 20) = X (17 : Fin 20) := hL _ (by decide) (by decide)
        have e18 : L (18 : Fin 20) = X (18 : Fin 20) := hL _ (by decide) (by decide)
        refine ⟨by simp [e0, e1, e3, e4, e5, e7, e8, e10, e11, e13, e14, e15, e17, e18], ?_⟩
        intro g hg
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ppOut, e0, e1, e3, e4, e5, e7, e8, e10, e11, e13, e14, e15, e17, e18])
    obtain ⟨s4, hs4, h4⟩ := quadraticSpan_drop_two h3 (1 : Fin 20) (11 : Fin 20)
      (0 : Fin 20) (14 : Fin 20) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (1 : ℂ) one_ne_zero (0 : MvPolynomial (Fin 20) ℂ)
      (by simp only [ppOut, Matrix.cons_val, one_smul]; ring) (by
        intro L hL
        have e0 : L (0 : Fin 20) = X (0 : Fin 20) := hL _ (by decide) (by decide)
        have e3 : L (3 : Fin 20) = X (3 : Fin 20) := hL _ (by decide) (by decide)
        have e4 : L (4 : Fin 20) = X (4 : Fin 20) := hL _ (by decide) (by decide)
        have e5 : L (5 : Fin 20) = X (5 : Fin 20) := hL _ (by decide) (by decide)
        have e7 : L (7 : Fin 20) = X (7 : Fin 20) := hL _ (by decide) (by decide)
        have e8 : L (8 : Fin 20) = X (8 : Fin 20) := hL _ (by decide) (by decide)
        have e10 : L (10 : Fin 20) = X (10 : Fin 20) := hL _ (by decide) (by decide)
        have e13 : L (13 : Fin 20) = X (13 : Fin 20) := hL _ (by decide) (by decide)
        have e14 : L (14 : Fin 20) = X (14 : Fin 20) := hL _ (by decide) (by decide)
        have e15 : L (15 : Fin 20) = X (15 : Fin 20) := hL _ (by decide) (by decide)
        have e17 : L (17 : Fin 20) = X (17 : Fin 20) := hL _ (by decide) (by decide)
        have e18 : L (18 : Fin 20) = X (18 : Fin 20) := hL _ (by decide) (by decide)
        refine ⟨by simp [e0, e3, e4, e5, e7, e8, e10, e13, e14, e15, e17, e18], ?_⟩
        intro g hg
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ppOut, e0, e3, e4, e5, e7, e8, e10, e13, e14, e15, e17, e18])
    obtain ⟨s5, hs5, h5⟩ := quadraticSpan_drop_two h4 (3 : Fin 20) (13 : Fin 20)
      (4 : Fin 20) (10 : Fin 20) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (1 : ℂ) one_ne_zero (0 : MvPolynomial (Fin 20) ℂ)
      (by simp only [ppOut, Matrix.cons_val, one_smul]; ring) (by
        intro L hL
        have e0 : L (0 : Fin 20) = X (0 : Fin 20) := hL _ (by decide) (by decide)
        have e4 : L (4 : Fin 20) = X (4 : Fin 20) := hL _ (by decide) (by decide)
        have e5 : L (5 : Fin 20) = X (5 : Fin 20) := hL _ (by decide) (by decide)
        have e7 : L (7 : Fin 20) = X (7 : Fin 20) := hL _ (by decide) (by decide)
        have e8 : L (8 : Fin 20) = X (8 : Fin 20) := hL _ (by decide) (by decide)
        have e10 : L (10 : Fin 20) = X (10 : Fin 20) := hL _ (by decide) (by decide)
        have e14 : L (14 : Fin 20) = X (14 : Fin 20) := hL _ (by decide) (by decide)
        have e15 : L (15 : Fin 20) = X (15 : Fin 20) := hL _ (by decide) (by decide)
        have e17 : L (17 : Fin 20) = X (17 : Fin 20) := hL _ (by decide) (by decide)
        have e18 : L (18 : Fin 20) = X (18 : Fin 20) := hL _ (by decide) (by decide)
        refine ⟨by simp [e0, e4, e5, e7, e8, e10, e14, e15, e17, e18], ?_⟩
        intro g hg
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp [ppOut, e0, e4, e5, e7, e8, e10, e14, e15, e17, e18])
    obtain ⟨s6, hs6, h6⟩ := quadraticSpan_drop_two h5 (5 : Fin 20) (15 : Fin 20)
      (4 : Fin 20) (18 : Fin 20) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (1 : ℂ) one_ne_zero (0 : MvPolynomial (Fin 20) ℂ)
      (by simp only [ppOut, Matrix.cons_val, one_smul]; ring) (by
        intro L hL
        have e0 : L (0 : Fin 20) = X (0 : Fin 20) := hL _ (by decide) (by decide)
        have e4 : L (4 : Fin 20) = X (4 : Fin 20) := hL _ (by decide) (by decide)
        have e7 : L (7 : Fin 20) = X (7 : Fin 20) := hL _ (by decide) (by decide)
        have e8 : L (8 : Fin 20) = X (8 : Fin 20) := hL _ (by decide) (by decide)
        have e10 : L (10 : Fin 20) = X (10 : Fin 20) := hL _ (by decide) (by decide)
        have e14 : L (14 : Fin 20) = X (14 : Fin 20) := hL _ (by decide) (by decide)
        have e17 : L (17 : Fin 20) = X (17 : Fin 20) := hL _ (by decide) (by decide)
        have e18 : L (18 : Fin 20) = X (18 : Fin 20) := hL _ (by decide) (by decide)
        refine ⟨by simp [e0, e4, e7, e8, e10, e14, e17, e18], ?_⟩
        intro g hg
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
        rcases hg with rfl | rfl | rfl | rfl <;> simp [ppOut, e0, e4, e7, e8, e10, e14, e17, e18])
    obtain ⟨s7, hs7, h7⟩ := quadraticSpan_drop_two h6 (7 : Fin 20) (17 : Fin 20)
      (8 : Fin 20) (14 : Fin 20) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (1 : ℂ) one_ne_zero (0 : MvPolynomial (Fin 20) ℂ)
      (by simp only [ppOut, Matrix.cons_val, one_smul]; ring) (by
        intro L hL
        have e0 : L (0 : Fin 20) = X (0 : Fin 20) := hL _ (by decide) (by decide)
        have e4 : L (4 : Fin 20) = X (4 : Fin 20) := hL _ (by decide) (by decide)
        have e8 : L (8 : Fin 20) = X (8 : Fin 20) := hL _ (by decide) (by decide)
        have e10 : L (10 : Fin 20) = X (10 : Fin 20) := hL _ (by decide) (by decide)
        have e14 : L (14 : Fin 20) = X (14 : Fin 20) := hL _ (by decide) (by decide)
        have e18 : L (18 : Fin 20) = X (18 : Fin 20) := hL _ (by decide) (by decide)
        refine ⟨by simp [e0, e4, e8, e10, e14, e18], ?_⟩
        intro g hg
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
        rcases hg with rfl | rfl | rfl <;> simp [ppOut, e0, e4, e8, e10, e14, e18])
    -- the outputs x_0 y_0, x_4 y_4, x_8 y_8 need three products
    obtain ⟨t1, ht1, g1⟩ := quadraticSpan_drop_one (g0 := ppOut 0) h7 (0 : Fin 20)
      (by simp [ppOut, MvPolynomial.X_ne_zero])
      (by intro L hL g hg; have e4 : L (4 : Fin 20) = X 4 := hL _ (by decide); have e14 : L (14 : Fin 20) = X 14 := hL _ (by decide); have e8 : L (8 : Fin 20) = X 8 := hL _ (by decide); have e18 : L (18 : Fin 20) = X 18 := hL _ (by decide); simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg; rcases hg with rfl | rfl <;> simp [ppOut, e4, e14, e8, e18])
    obtain ⟨t2, ht2, g2⟩ := quadraticSpan_drop_one (g0 := ppOut 4) g1 (4 : Fin 20)
      (by simp [ppOut, MvPolynomial.X_ne_zero])
      (by intro L hL g hg; have e8 : L (8 : Fin 20) = X 8 := hL _ (by decide); have e18 : L (18 : Fin 20) = X 18 := hL _ (by decide); simp only [Set.mem_singleton_iff] at hg; rw [hg]; simp [ppOut, e8, e18])
    obtain ⟨t3, rfl⟩ := quadraticSpan_pos g2 (Set.mem_singleton (ppOut 8))
      (by simp [ppOut, MvPolynomial.X_ne_zero])
    omega


end PreprojectiveAlgebrasTypeA.R004272