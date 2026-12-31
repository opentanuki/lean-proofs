import Mathlib.Basic.Complex.Basic
import Catalogue.UpperTriangularMatrixAlgebras
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Catalogue.Hessian

namespace UpperTriangularMatrixAlgebras.R004143
open OpenTanuki Catalogue

open MvPolynomial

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

/-- Elimination of one variable: if some output of a quadratic algorithm with `s + 1` products
depends on `X_v`, a factor of one product involves `X_v`, and substituting for `X_v` the solution
of that factor vanishing gives a quadratic algorithm with `s` products for the substituted
outputs. The substitution fixes every other variable. -/
theorem quadraticWithin_drop {F : Type*} [Field F] {N d s : ℕ}
    {g : Fin d → MvPolynomial (Fin N) F} (hq : StraightLine.QuadraticWithin g (s + 1))
    (v : Fin N) (hdep : ∃ o, MvPolynomial.aeval (Function.update MvPolynomial.X v 0) (g o) ≠ g o) :
    ∃ L : Fin N → MvPolynomial (Fin N) F, (∀ i, (L i).IsHomogeneous 1) ∧
      (∀ i, i ≠ v → L i = MvPolynomial.X i) ∧
      StraightLine.QuadraticWithin (fun o => MvPolynomial.aeval L (g o)) s := by
  classical
  obtain ⟨a, b, ha, hb, hspan⟩ := hq
  have hex : ∃ t, (a t).coeff (Finsupp.single v 1) ≠ 0 ∨ (b t).coeff (Finsupp.single v 1) ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_or, not_not] at hcon
    obtain ⟨o, ho⟩ := hdep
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
    exact hfix _ (hspan o)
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
    fun j => MvPolynomial.aeval L (b (t0.succAbove j)), fun j => ?_, fun j => ?_, fun o => ?_⟩
  · simpa only [mul_one] using (ha _).aeval L hLhom
  · simpa only [mul_one] using (hb _).aeval L hLhom
  · have hm := Submodule.mem_map_of_mem (f := (MvPolynomial.aeval L).toLinearMap) (hspan o)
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

/-- Elimination of two variables `X_v` and `X_w` that occur only in the last output, which
contains the terms `X_p X_w` and `c X_v X_q` with `c ≠ 0`: every quadratic algorithm for the outputs
uses two more products than one for the other outputs. -/
theorem quadraticWithin_drop_two {F : Type*} [Field F] {N d s : ℕ}
    {g : Fin (d + 1) → MvPolynomial (Fin N) F} (hq : StraightLine.QuadraticWithin g s)
    (v w p q : Fin N) (hvw : v ≠ w) (hpv : p ≠ v) (hpw : p ≠ w) (hqv : q ≠ v) (hqw : q ≠ w)
    (hpq : p ≠ q) (c : F) (hc : c ≠ 0) (R : MvPolynomial (Fin N) F)
    (hlast : g (Fin.last d) = MvPolynomial.X p * MvPolynomial.X w +
      c • (MvPolynomial.X v * MvPolynomial.X q) + R)
    (hfix : ∀ L : Fin N → MvPolynomial (Fin N) F, (∀ i, i ≠ v → i ≠ w → L i = MvPolynomial.X i) →
      MvPolynomial.aeval L R = R ∧ ∀ o : Fin d, MvPolynomial.aeval L (g o.castSucc) = g o.castSucc) :
    ∃ s', s = s' + 2 ∧ StraightLine.QuadraticWithin (fun o : Fin d => g o.castSucc) s' := by
  classical
  have hXX (a b : Fin N) : (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin N) F) ≠ 0 :=
    mul_ne_zero (MvPolynomial.X_ne_zero a) (MvPolynomial.X_ne_zero b)
  have hzero : ∀ {d' : ℕ} {g' : Fin d' → MvPolynomial (Fin N) F},
      StraightLine.QuadraticWithin g' 0 → ∀ o, g' o = 0 := by
    intro d' g' h o
    obtain ⟨a, b, -, -, hs⟩ := h
    have := hs o
    simpa using this
  -- the first elimination
  have hv0 : MvPolynomial.aeval (Function.update MvPolynomial.X v 0) (g (Fin.last d)) =
      MvPolynomial.X p * MvPolynomial.X w + R := by
    have hR := (hfix (Function.update MvPolynomial.X v 0) fun i hi _ => Function.update_of_ne hi _ _).1
    rw [hlast, map_add, map_add, hR, map_smul, map_mul, map_mul]
    simp [Function.update_of_ne hpv, Function.update_of_ne hvw.symm, Function.update_of_ne hqv]
  have hdep1 : ∃ o, MvPolynomial.aeval (Function.update MvPolynomial.X v 0) (g o) ≠ g o := by
    refine ⟨Fin.last d, ?_⟩
    rw [hv0, hlast]
    intro h
    have h' : c • (MvPolynomial.X v * MvPolynomial.X q : MvPolynomial (Fin N) F) = 0 := by
      linear_combination h.symm
    exact (smul_ne_zero hc (hXX v q)) h'
  obtain ⟨s1, rfl⟩ : ∃ s1, s = s1 + 1 := by
    rcases s with _ | s1
    · exfalso
      obtain ⟨o, ho⟩ := hdep1
      exact ho (by rw [hzero hq o, map_zero])
    · exact ⟨s1, rfl⟩
  obtain ⟨L1, hL1, hL1i, hq1⟩ := quadraticWithin_drop hq v hdep1
  have hg1 : MvPolynomial.aeval L1 (g (Fin.last d)) =
      MvPolynomial.X p * MvPolynomial.X w + c • (L1 v * MvPolynomial.X q) + R := by
    have hR := (hfix L1 fun i hi _ => hL1i i hi).1
    rw [hlast, map_add, map_add, hR, map_smul, map_mul, map_mul, MvPolynomial.aeval_X,
      MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X, hL1i p hpv, hL1i w hvw.symm,
      hL1i q hqv]
  -- the second elimination
  have hdep2 : ∃ o, MvPolynomial.aeval (Function.update MvPolynomial.X w 0)
      (MvPolynomial.aeval L1 (g o)) ≠ MvPolynomial.aeval L1 (g o) := by
    refine ⟨Fin.last d, ?_⟩
    intro h
    rw [hg1] at h
    have hR := (hfix (Function.update MvPolynomial.X w 0) fun i _ hi => Function.update_of_ne hi _ _).1
    rw [map_add, map_add, hR, map_smul, map_mul, map_mul] at h
    simp only [MvPolynomial.aeval_X, Function.update_self, Function.update_of_ne hpw,
      Function.update_of_ne hqw, mul_zero, zero_add] at h
    -- set `X_q` to zero in both sides
    have h2 := congrArg (MvPolynomial.aeval (R := F)
      (Function.update (MvPolynomial.X : Fin N → MvPolynomial (Fin N) F) q 0)) h
    simp only [map_add, map_smul, map_mul, MvPolynomial.aeval_X, Function.update_self, mul_zero,
      smul_zero, zero_add, add_zero, Function.update_of_ne hpq, Function.update_of_ne hqw.symm] at h2
    have h4 : (MvPolynomial.X p * MvPolynomial.X w : MvPolynomial (Fin N) F) = 0 := by
      linear_combination -h2
    exact hXX p w h4
  obtain ⟨s2, rfl⟩ : ∃ s2, s1 = s2 + 1 := by
    rcases s1 with _ | s2
    · exfalso
      obtain ⟨o, ho⟩ := hdep2
      exact ho (by rw [hzero hq1 o, map_zero])
    · exact ⟨s2, rfl⟩
  obtain ⟨L2, hL2, hL2i, hq2⟩ := quadraticWithin_drop hq1 w hdep2
  refine ⟨s2, by ring, ?_⟩
  obtain ⟨a, b, ha, hb, hs⟩ := hq2
  refine ⟨a, b, ha, hb, fun o => ?_⟩
  have h1 := (hfix L1 fun i hi _ => hL1i i hi).2 o
  have h2 := (hfix L2 fun i _ hi => hL2i i hi).2 o
  have := hs o.castSucc
  simp only at this
  rwa [h1, h2] at this

/-- A nonzero output needs at least one product. -/
theorem one_le_of_quadraticWithin {F : Type*} [Field F] {N d s : ℕ}
    {g : Fin d → MvPolynomial (Fin N) F} (hq : StraightLine.QuadraticWithin g s) (o : Fin d)
    (ho : g o ≠ 0) : 1 ≤ s := by
  rcases s with _ | s
  · obtain ⟨a, b, -, -, hs⟩ := hq
    have h := hs o
    simp only [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at h
    exact absurd h ho
  · omega

/-- The integer structure constants of `T_2` in the basis `E_11, E_12, E_22`. -/
def ut2 : Tensor 3 3 3 ℤ := fun a b c =>
  if (a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 1) ∨ (a = 1 ∧ b = 2 ∧ c = 1) ∨
    (a = 2 ∧ b = 2 ∧ c = 2) then 1 else 0

theorem structureTensor_entry (i j k l p q : Fin 2) (h1 : i ≤ j) (h2 : k ≤ l) (h3 : p ≤ q) :
    structureTensor (UpperTriangularMatrixAlgebras.basis 2 ℂ) (upperCoord 2 i j h1)
      (upperCoord 2 k l h2) (upperCoord 2 p q h3) =
      if j = k ∧ i = p ∧ l = q then 1 else 0 := by
  simp only [structureTensor, bilinearTensor, LinearMap.mul_apply',
    UpperTriangularMatrixAlgebras.basis_repr, Subalgebra.coe_mul,
    UpperTriangularMatrixAlgebras.basis_apply]
  simp only [Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> fin_cases p <;> fin_cases q <;>
    simp_all

theorem structureTensor_eq : structureTensor (UpperTriangularMatrixAlgebras.basis 2 ℂ) =
    fun a b c => ((ut2 a b c : ℤ) : ℂ) := by
  have hs : ∀ a : Fin (2 * (2 + 1) / 2), ∃ i j : Fin 2, ∃ h : i ≤ j, upperCoord 2 i j h = a := by
    decide
  have hc : ∀ (i j k l p q : Fin 2) (h1 : i ≤ j) (h2 : k ≤ l) (h3 : p ≤ q),
      ((if j = k ∧ i = p ∧ l = q then 1 else 0 : ℤ)) =
        ut2 (upperCoord 2 i j h1) (upperCoord 2 k l h2) (upperCoord 2 p q h3) := by
    decide
  funext a b c
  obtain ⟨i, j, h1, rfl⟩ := hs a
  obtain ⟨k, l, h2, rfl⟩ := hs b
  obtain ⟨p, q, h3, rfl⟩ := hs c
  rw [structureTensor_entry, ← hc i j k l p q h1 h2 h3]
  push_cast
  rfl

/-- The outputs of `T_2`: `x_11 y_11`, `x_11 y_12 + x_12 y_22`, `x_22 y_22`. -/
theorem bp_ut2 : (Tensor.bilinearPolynomial (fun a b c => ((ut2 a b c : ℤ) : ℂ) :
    Tensor 3 3 3 ℂ)) = ![X (Fin.castAdd 3 0) * X (Fin.natAdd 3 0),
      X (Fin.castAdd 3 0) * X (Fin.natAdd 3 1) + X (Fin.castAdd 3 1) * X (Fin.natAdd 3 2),
      X (Fin.castAdd 3 2) * X (Fin.natAdd 3 2)] := by
  funext o
  rw [Tensor.bilinearPolynomial_eq_sum]
  fin_cases o <;> simp [Fin.sum_univ_three, ut2]


theorem src_main  :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.upperTriangularMatrixMultiplication 2 ℂ)) = 4 := by
  have hb := quadraticComplexity_bilinearPolynomials_mul (UpperTriangularMatrixAlgebras.basis 2 ℂ)
  rw [structureTensor_eq] at hb
  change StraightLine.quadraticComplexity
    (bilinearPolynomials (LinearMap.mul ℂ (UpperTriangularMatrixAlgebras 2 ℂ))) = 4
  rw [hb]
  show StraightLine.quadraticComplexity (Tensor.bilinearPolynomial
    (fun a b c => ((ut2 a b c : ℤ) : ℂ) : Tensor 3 3 3 ℂ)) = 4
  apply le_antisymm
  · exact (Tensor.quadraticComplexity_le_tensorRank _).trans
      ((Tensor.tensorRank_le_card_support ut2 _ (fun i j o h => by simp [h])).trans (by decide))
  · set c := StraightLine.quadraticComplexity (Tensor.bilinearPolynomial
      (fun a b c => ((ut2 a b c : ℤ) : ℂ) : Tensor 3 3 3 ℂ)) with hc
    have hq : StraightLine.QuadraticWithin (Tensor.bilinearPolynomial
        (fun a b c => ((ut2 a b c : ℤ) : ℂ) : Tensor 3 3 3 ℂ)) c :=
      Nat.sInf_mem (Tensor.exists_quadraticWithin_bilinearPolynomial _)
    rw [bp_ut2] at hq
    have hq' : StraightLine.QuadraticWithin (![X (Fin.castAdd 3 0) * X (Fin.natAdd 3 0),
        X (Fin.castAdd 3 2) * X (Fin.natAdd 3 2),
        X (Fin.castAdd 3 0) * X (Fin.natAdd 3 1) + X (Fin.castAdd 3 1) * X (Fin.natAdd 3 2)] :
          Fin 3 → MvPolynomial (Fin (3 + 3)) ℂ) c := by
      obtain ⟨a, b, ha, hb, hs⟩ := hq
      exact ⟨a, b, ha, hb, fun o => by fin_cases o; exacts [hs 0, hs 2, hs 1]⟩
    obtain ⟨s1, hs1, hq1⟩ := quadraticWithin_drop_two hq' (Fin.castAdd 3 1) (Fin.natAdd 3 1)
      (Fin.castAdd 3 0) (Fin.natAdd 3 2) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (1 : ℂ) one_ne_zero 0 (by simp) (by
        intro L hL
        have h0 : L 0 = X 0 := hL 0 (by decide) (by decide)
        have h3 : L 3 = X 3 := hL 3 (by decide) (by decide)
        have h2 : L 2 = X 2 := hL 2 (by decide) (by decide)
        have h5 : L 5 = X 5 := hL 5 (by decide) (by decide)
        refine ⟨map_zero _, fun o => ?_⟩
        fin_cases o <;> simp [h0, h2, h3, h5])
    rcases s1 with _ | s2
    · exfalso
      have := one_le_of_quadraticWithin hq1 0 (by simp [MvPolynomial.X_ne_zero])
      omega
    · obtain ⟨L, -, hLi, hq2⟩ := quadraticWithin_drop hq1 (Fin.castAdd 3 0) ⟨0, by
        simp only [Fin.castSucc_zero, Matrix.cons_val_zero, map_mul, aeval_X,
          Function.update_self, zero_mul]
        exact (mul_ne_zero (X_ne_zero _) (X_ne_zero _)).symm⟩
      have h1 := one_le_of_quadraticWithin hq2 1 (by
        have h2 : L (Fin.castAdd 3 2) = X (Fin.castAdd 3 2) := hLi _ (by decide)
        have h5 : L (Fin.natAdd 3 2) = X (Fin.natAdd 3 2) := hLi _ (by decide)
        show MvPolynomial.aeval L (X (Fin.castAdd 3 2) * X (Fin.natAdd 3 2)) ≠ 0
        rw [map_mul, aeval_X, aeval_X, h2, h5]
        exact mul_ne_zero (X_ne_zero _) (X_ne_zero _))
      omega

/-- Every straight-line program for homogeneous quadratic polynomials yields a quadratic
algorithm with no more products than its operations (the quadratic parts of its wires lie in
the span of its products of linear forms). -/
theorem quad_le_tc {F : Type} [Field F] {d n : ℕ} (f : Fin d → MvPolynomial (Fin n) F)
    (hhom : ∀ k, (f k).IsHomogeneous 2)
    (hne : ∃ c, StraightLine.ComputableWithin StraightLine.Costs.total f c) :
    StraightLine.quadraticComplexity f ≤ StraightLine.totalComplexity f := by
  obtain ⟨m, P, outs, hP, hcost⟩ := (Nat.sInf_mem hne :
    StraightLine.ComputableWithin StraightLine.Costs.total f (StraightLine.totalComplexity f))
  obtain ⟨a, b, ha, hb, hspan⟩ := P.exists_quadraticProducts
  have hq : StraightLine.QuadraticWithin f (P.cost StraightLine.Costs.multiplicative) :=
    ⟨a, b, ha, hb, fun k => by
      have h := hspan (outs k)
      rwa [hP k, MvPolynomial.homogeneousComponent_eq_self (hhom k)] at h⟩
  have hm : P.cost StraightLine.Costs.multiplicative ≤ P.cost StraightLine.Costs.total :=
    StraightLine.Program.cost_mono (w := StraightLine.Costs.multiplicative)
      (w' := StraightLine.Costs.total) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl P
  exact (StraightLine.quadraticComplexity_le hq).trans (hm.trans hcost)


theorem main  :
    4 ≤ OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.UpperTriangularMatrixAlgebras.basis 2 ℂ) (Catalogue.UpperTriangularMatrixAlgebras.basis 2 ℂ) (Catalogue.UpperTriangularMatrixAlgebras.basis 2 ℂ) (Catalogue.upperTriangularMatrixMultiplication 2 ℂ)) := by
  have h := quad_le_tc (coordinatePolynomialsIn (UpperTriangularMatrixAlgebras.basis 2 ℂ)
      (UpperTriangularMatrixAlgebras.basis 2 ℂ) (UpperTriangularMatrixAlgebras.basis 2 ℂ)
      (Catalogue.upperTriangularMatrixMultiplication 2 ℂ))
    (fun k => Tensor.bilinearPolynomial_isHomogeneous _ k)
    (exists_computableWithin_coordinatePolynomialsIn (UpperTriangularMatrixAlgebras.basis 2 ℂ)
      (UpperTriangularMatrixAlgebras.basis 2 ℂ) (UpperTriangularMatrixAlgebras.basis 2 ℂ)
      (Catalogue.upperTriangularMatrixMultiplication 2 ℂ) _)
  rw [quadraticComplexity_coordinatePolynomialsIn, src_main] at h
  exact h

end UpperTriangularMatrixAlgebras.R004143