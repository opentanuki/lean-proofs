import OpenTanuki.Algebra.LocalRank
import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.MatrixAlgebrasOverQuaternions

/-! Over every field `F` of characteristic other than `2`, multiplication in the algebra `M_n(ℍ_F)`
of quaternion matrices has tensor rank at least `8 n² - 1`. The algebra is simple of dimension
`4 n²`, so it has exactly one maximal two-sided ideal, and the Alder-Strassen theorem bounds the
rank by `2 n - 1` for an associative algebra of dimension `n` with one maximal two-sided ideal. -/

namespace MatrixAlgebrasOverQuaternions.R008044

open OpenTanuki Catalogue Module

/-- Over every field `F` of characteristic other than `2`, multiplication in the algebra `M_n(ℍ_F)`
of quaternion matrices has tensor rank at least `8 n² - 1`. -/
theorem main (n : ℕ) (F : Type*) [Field F] (hn : 0 < n) (h2 : (2 : F) ≠ 0) :
    2 * (4 * (n * n)) - 1 ≤ bilinearRank (quaternionMatrixMultiplication n F) := by
  have : IsSimpleRing (MatrixAlgebrasOverQuaternions n F) := Catalogue.MatrixAlgebrasOverQuaternions.isSimple hn h2
  have h := algebraRank_alderStrassen_simple F (MatrixAlgebrasOverQuaternions n F)
  rw [finrank_eq_of_basis (Catalogue.MatrixAlgebrasOverQuaternions.basis n F)] at h
  exact h

end MatrixAlgebrasOverQuaternions.R008044
