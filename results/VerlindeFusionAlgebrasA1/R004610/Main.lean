import Catalogue.VerlindeFusionAlgebrasA1
import Catalogue.Properties.VerlindeFusionAlgebrasA1
import Catalogue.Properties.Support.StructAlgRings
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Algebra.QuadraticAlderStrassen
import OpenTanuki.Algebra.Wedderburn
import OpenTanuki.Standard.Strassen
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, a quadratic algorithm for the multiplication of the Verlinde fusion
algebra `V_k(sl_2)` needs exactly `k + 1` products. The coefficient of `V_0` in `V_i V_j` is
`δ_ij`, and the structure constants are real, so `τ(x x̄) = ∑ |x_i|²` for the coefficient `τ` of
`V_0` and the coordinatewise conjugate `x̄`, which is multiplicative. Hence `x² = 0` forces
`x x̄ = 0` and then `x = 0`: the commutative algebra is reduced, hence semisimple, and over an
algebraically closed field isomorphic to `ℂ^(k+1)`. Its multiplication has tensor rank at most
`k + 1`, and the Alder–Strassen bound for products of simple algebras gives at least `k + 1`. -/

namespace VerlindeFusionAlgebrasA1.R004610
open OpenTanuki Catalogue Module

/-- In a product of matrix algebras that is isomorphic to a commutative algebra, every factor has
size one. -/
theorem sizes_eq_one {F : Type*} [Field F] {A : Type*} [Ring A] [Algebra F A]
    (hcomm : ∀ x y : A, x * y = y * x) {t : ℕ}
    {d : Fin t → ℕ} (hd : ∀ i, NeZero (d i))
    (e : A ≃ₐ[F] (∀ i, Matrix (Fin (d i)) (Fin (d i)) F)) (i : Fin t) : d i = 1 := by
  have h0 := (hd i).ne
  by_contra hne
  have h2 : 1 < d i := by omega
  let a0 : Fin (d i) := ⟨0, by omega⟩
  let a1 : Fin (d i) := ⟨1, h2⟩
  let X : ∀ j, Matrix (Fin (d j)) (Fin (d j)) F := Pi.single i (Matrix.single a0 a1 1)
  let Y : ∀ j, Matrix (Fin (d j)) (Fin (d j)) F := Pi.single i (Matrix.single a1 a0 1)
  have hXY : X * Y = Y * X := by
    have h : e (e.symm X * e.symm Y) = e (e.symm Y * e.symm X) := by rw [hcomm]
    simpa only [map_mul, AlgEquiv.apply_symm_apply] using h
  have h := congrFun (congrFun (congrFun hXY i) a0) a0
  have hne' : a1 ≠ a0 := by
    intro h'
    have := congrArg Fin.val h'
    simp [a0, a1] at this
  simp only [Pi.mul_apply, X, Y, Pi.single_eq_same, Matrix.single_mul_single_same, mul_one] at h
  rw [Matrix.single_apply_same, Matrix.single_apply_of_row_ne hne'] at h
  exact one_ne_zero h

/-- A commutative semisimple algebra over an algebraically closed field needs exactly its
dimension in products in a quadratic algorithm for its multiplication. -/
theorem quadraticComplexity_comm_semisimple (F : Type) [Field F] [IsAlgClosed F] (A : Type)
    [Ring A] [Algebra F A] [Module.Finite F A] [IsSemisimpleRing A]
    (hcomm : ∀ x y : A, x * y = y * x) :
    OpenTanuki.StraightLine.quadraticComplexity
      (OpenTanuki.bilinearPolynomials (LinearMap.mul F A)) = finrank F A := by
  obtain ⟨t, d, hd, ⟨e⟩, -, hup⟩ := algebraRank_wedderburn_isAlgClosed F A
  have hd1 := sizes_eq_one hcomm hd e
  have hdim : finrank F A = t := by
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
    simp [Module.finrank_matrix, hd1]
  suffices hq : OpenTanuki.StraightLine.quadraticComplexity
      (OpenTanuki.bilinearPolynomials (LinearMap.mul F A)) = t by
    rw [hq, hdim]
  apply le_antisymm
  · refine (quadraticComplexity_bilinearPolynomials_le_bilinearRank _).trans ?_
    change algebraRank F A ≤ t
    refine hup.trans ?_
    have h1 : ∀ i, tensorRank (Tensor.matMul (d i) (d i) (d i) : Tensor _ _ _ F) ≤ 1 := by
      intro i
      rw [hd1 i]
      simpa using tensorRank_matMul_two_pow_le (R := F) 0
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    simp
  · apply le_quadraticComplexity_of_forall
    intro r h
    have hs := QuadraticAlgorithmWithin.sum_simple_le F
      (fun i => Matrix (Fin (d i)) (Fin (d i)) F) (h.congr_mul e)
    have hsum : (∑ i, (2 * finrank F (Matrix (Fin (d i)) (Fin (d i)) F) - 1)) = t := by
      simp [Module.finrank_matrix, hd1]
    omega

/-- The coefficient of `V_0` in `V_i V_j` is `δ_ij`. -/
theorem tensor_zero (k : ℕ) (a b : Fin (k + 1)) :
    VerlindeFusionAlgebrasA1.tensor k ℂ a b 0 = if a = b then 1 else 0 := by
  unfold VerlindeFusionAlgebrasA1.tensor
  by_cases h : a = b
  · subst h
    rw [ite_eq_left rfl, ite_eq_left]
    refine ⟨by simp, by simp, ?_⟩
    simp only [Fin.val_zero, add_zero]
    exact ⟨a, rfl⟩
  · rw [ite_eq_right h, ite_eq_right]
    rintro ⟨h1, -, -⟩
    apply h
    apply Fin.ext
    simp only [Fin.val_zero, Nat.le_zero, Int.natAbs_eq_zero, sub_eq_zero] at h1
    exact_mod_cast h1

/-- The structure constants are real. -/
theorem conj_tensor (k : ℕ) (a b l : Fin (k + 1)) :
    (starRingEnd ℂ) (VerlindeFusionAlgebrasA1.tensor k ℂ a b l) =
      VerlindeFusionAlgebrasA1.tensor k ℂ a b l := by
  unfold VerlindeFusionAlgebrasA1.tensor
  split_ifs <;> simp

/-- The coordinatewise complex conjugate. -/
noncomputable def cj (k : ℕ) (x : VerlindeFusionAlgebrasA1 k ℂ) : VerlindeFusionAlgebrasA1 k ℂ :=
  StructAlg.equivFun.symm fun i => (starRingEnd ℂ) (x i)

theorem cj_apply (k : ℕ) (x : VerlindeFusionAlgebrasA1 k ℂ) (i : Fin (k + 1)) :
    cj k x i = (starRingEnd ℂ) (x i) := rfl

theorem cj_cj (k : ℕ) (x : VerlindeFusionAlgebrasA1 k ℂ) : cj k (cj k x) = x :=
  StructAlg.ext fun i => by simp [cj_apply]

theorem cj_mul (k : ℕ) (x y : VerlindeFusionAlgebrasA1 k ℂ) :
    cj k (x * y) = cj k x * cj k y :=
  StructAlg.ext fun l => by
    rw [cj_apply, StructAlg.mul_apply, StructAlg.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, map_mul, conj_tensor, cj_apply, cj_apply]

/-- `τ(z z̄) = 0` forces `z = 0`. -/
theorem eq_zero_of_trace (k : ℕ) (z : VerlindeFusionAlgebrasA1 k ℂ) (h : (z * cj k z) 0 = 0) :
    z = 0 := by
  rw [StructAlg.mul_apply] at h
  have h' : (∑ a, ((Complex.normSq (z a) : ℝ) : ℂ)) = 0 := by
    rw [← h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · rw [tensor_zero, ite_eq_left rfl, one_mul, cj_apply, Complex.mul_conj]
    · intro b _ hb
      rw [tensor_zero, ite_eq_right (Ne.symm hb), zero_mul, zero_mul]
    · simp
  have h2 : (∑ a, Complex.normSq (z a)) = 0 := by
    exact_mod_cast h'
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ => Complex.normSq_nonneg (z a))).1 h2
  exact StructAlg.ext fun a => by
    rw [StructAlg.zero_apply]
    exact Complex.normSq_eq_zero.1 (h3 a (Finset.mem_univ _))

/-- The Verlinde fusion algebra over `ℂ` is semisimple. -/
theorem isSemisimple (k : ℕ) : IsSemisimpleRing (VerlindeFusionAlgebrasA1 k ℂ) := by
  have hcomm := Properties.isCommutative_iff.1 (VerlindeFusionAlgebrasA1.isCommutative k ℂ)
  let _ : CommRing (VerlindeFusionAlgebrasA1 k ℂ) :=
    { (inferInstance : Ring (VerlindeFusionAlgebrasA1 k ℂ)) with mul_comm := hcomm }
  have : IsArtinianRing (VerlindeFusionAlgebrasA1 k ℂ) := .of_finite ℂ _
  have : IsReduced (VerlindeFusionAlgebrasA1 k ℂ) := by
    refine (isReduced_iff_pow_one_lt 2 (by norm_num)).2 fun x hx => ?_
    rw [pow_two] at hx
    have hy : cj k (x * cj k x) = x * cj k x := by
      rw [cj_mul, cj_cj, mul_comm]
    have hyy : (x * cj k x) * cj k (x * cj k x) = 0 := by
      rw [hy]
      calc x * cj k x * (x * cj k x) = (x * x) * (cj k x * cj k x) := by ring
        _ = 0 := by rw [hx, zero_mul]
    have h0 : x * cj k x = 0 := eq_zero_of_trace k _ (by rw [hyy]; rfl)
    exact eq_zero_of_trace k x (by rw [h0]; rfl)
  exact IsArtinianRing.isSemisimpleRing_of_isReduced _

theorem main (k : ℕ) :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.verlindeA1FusionMultiplication k ℂ)) = (k + 1) := by
  have := isSemisimple k
  have h := quadraticComplexity_comm_semisimple ℂ (VerlindeFusionAlgebrasA1 k ℂ)
    (Properties.isCommutative_iff.1 (VerlindeFusionAlgebrasA1.isCommutative k ℂ))
  have hd : finrank ℂ (VerlindeFusionAlgebrasA1 k ℂ) = k + 1 := by
    rw [Module.finrank_eq_card_basis (VerlindeFusionAlgebrasA1.basis k ℂ), Fintype.card_fin]
  exact h.trans hd

end VerlindeFusionAlgebrasA1.R004610