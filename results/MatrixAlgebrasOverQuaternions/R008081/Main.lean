import OpenTanuki.Algebra.NaiveBounds
import Catalogue.MatrixAlgebrasOverQuaternions

/-! Over every commutative ring with the strong rank condition, the product of an `m × n` matrix
over the quaternions `ℍ_R` with a quaternion vector of length `n`, written in coordinates, has
tensor rank at most `16 m n`: the vector has `4 n` coordinates and the result `4 m`, and one product
for each pair of a coordinate of the vector and a coordinate of the result suffices. -/

namespace MatrixAlgebrasOverQuaternions.R008081

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the quaternion matrix-vector
product `M_{m×n}(ℍ_R) × ℍ_R^n → ℍ_R^m` in coordinates has tensor rank at most `16 m n`. -/
theorem main (m n : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (quaternionMatrixVectorProduct m n R) ≤ 4 * n * (4 * m) := by
  have h := bilinearRank_le_finrank_output_mul_finrank (quaternionMatrixVectorProduct m n R)
  rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at h
  exact h

end MatrixAlgebrasOverQuaternions.R008081
