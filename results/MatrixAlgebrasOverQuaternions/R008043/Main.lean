import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.MatrixAlgebrasOverQuaternions

/-! Over every field `F`, multiplication in the algebra `M_n(ℍ_F)` of quaternion matrices has tensor
rank at least `4 n²`. The algebra is unital of dimension `4 n²`, so every element is the product of
the identity with itself, and the values of multiplication span the whole algebra. -/

namespace MatrixAlgebrasOverQuaternions.R008043

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in the algebra `M_n(ℍ_F)` of quaternion matrices has tensor
rank at least `4 n²`. -/
theorem main (n : ℕ) (F : Type*) [Field F] :
    4 * (n * n) ≤ bilinearRank (quaternionMatrixMultiplication n F) := by
  have h := finrank_le_algebraRank_of_isUnital
    (F := F) (Catalogue.MatrixAlgebrasOverQuaternions.isUnital n F)
  rw [finrank_eq_of_basis (Catalogue.MatrixAlgebrasOverQuaternions.basis n F)] at h
  exact h

end MatrixAlgebrasOverQuaternions.R008043
