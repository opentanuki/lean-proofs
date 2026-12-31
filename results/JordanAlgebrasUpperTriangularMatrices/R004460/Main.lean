import Catalogue.JordanAlgebrasUpperTriangularMatrices
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import Mathlib.Data.Rat.Floor
import Catalogue.Properties.JordanAlgebrasUpperTriangularMatrices

/-! The Jordan algebra of upper triangular matrices is unital, so every coordinate of both factors occurs in the product and every program for its n(n+1)/2 outputs performs at least n(n+1)/2 operations. -/

namespace JordanAlgebrasUpperTriangularMatrices.R004460
open OpenTanuki Catalogue Module

/-- If every product `f (b i) (b j)` vanishes for a fixed `i`, then `f (b i)` vanishes. -/
theorem apply_eq_zero_of_basis {F : Type*} [Field F] {M : Type*} [AddCommGroup M] [Module F M]
    {d : ℕ} (b : Basis (Fin d) F M) (f : M →ₗ[F] M →ₗ[F] M) (x : M)
    (h : ∀ j, f x (b j) = 0) (y : M) : f x y = 0 := by
  rw [← b.sum_repr y, map_sum]
  simp [h]

/-- A bilinear map with a two-sided unit `e` needs at least `d` operations in every basis of
size `d`: every variable of both blocks occurs. -/
theorem le_totalComplexity_of_unit {F : Type*} [Field F] {M : Type*} [AddCommGroup M]
    [Module F M] {d : ℕ} (b : Basis (Fin d) F M) (f : M →ₗ[F] M →ₗ[F] M) (e : M)
    (hl : ∀ x, f e x = x) (hr : ∀ x, f x e = x) :
    d ≤ StraightLine.totalComplexity (coordinatePolynomialsIn b b b f) := by
  classical
  have h1 : ∀ i, ∃ j o, bilinearTensor b b b f i j o ≠ 0 := by
    intro i
    by_contra hc
    push Not at hc
    have hz : ∀ j, f (b i) (b j) = 0 := fun j => b.repr.injective (by
      ext o; simpa [bilinearTensor] using hc j o)
    exact b.ne_zero i ((hr (b i)).symm.trans (apply_eq_zero_of_basis b f _ hz e))
  have h2 : ∀ j, ∃ i o, bilinearTensor b b b f i j o ≠ 0 := by
    intro j
    by_contra hc
    push Not at hc
    have hz : ∀ i, f.flip (b j) (b i) = 0 := fun i => b.repr.injective (by
      ext o; simpa [bilinearTensor] using hc i o)
    exact b.ne_zero j ((hl (b j)).symm.trans (apply_eq_zero_of_basis b f.flip _ hz e))
  have h := Tensor.add_le_totalComplexity_of_forall (bilinearTensor b b b f) h1 h2
  unfold coordinatePolynomialsIn
  omega

theorem cast_tri (n : ℕ) : (((n * (n + 1) / 2 : ℕ)) : ℚ) = (n : ℚ) * ((n : ℚ) + 1) / 2 := by
  rw [Nat.cast_div (Nat.even_mul_succ_self n).two_dvd (by norm_num)]
  push_cast
  ring

theorem main (n : ℕ) (F : Type) [Field F] [CharZero F] [Invertible (2 : F)] (h_n : 2 ≤ n) :
    (((n : ℚ) * ((n : ℚ) + (1 : ℚ))) / (2 : ℚ)) ≤ ((OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.JordanAlgebrasUpperTriangularMatrices.basis n F) (Catalogue.JordanAlgebrasUpperTriangularMatrices.basis n F) (Catalogue.JordanAlgebrasUpperTriangularMatrices.basis n F) (Catalogue.triangularJordanProduct n F)) : ℕ) : ℚ) := by
  have _ := h_n
  rw [← cast_tri, Nat.cast_le]
  obtain ⟨e, he⟩ := @IsUnital.isUnital _ _ (JordanAlgebrasUpperTriangularMatrices.isUnital n F)
  exact le_totalComplexity_of_unit _ _ e (fun x => (he x).1) (fun x => (he x).2)

end JordanAlgebrasUpperTriangularMatrices.R004460