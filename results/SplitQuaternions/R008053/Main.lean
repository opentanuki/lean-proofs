import OpenTanuki.Algebra.LocalRank
import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.SplitQuaternions

/-! Over every field `F` of characteristic other than `2`, multiplication in the split quaternions
`ℍˢ_F` has tensor rank at least `7`. The algebra is simple of dimension `4`, so it has exactly one
maximal two-sided ideal, and the Alder-Strassen theorem bounds the rank by `2 n - 1` for an
associative algebra of dimension `n` with one maximal two-sided ideal. -/

namespace SplitQuaternions.R008053

open OpenTanuki Catalogue Module

/-- Over every field `F` of characteristic other than `2`, multiplication in the split quaternions
`ℍˢ_F` has tensor rank at least `7`. -/
theorem main (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) :
    2 * 4 - 1 ≤ bilinearRank (splitQuaternionMultiplication F) := by
  have : IsSimpleRing (SplitQuaternions F) := Catalogue.SplitQuaternions.isSimple h2
  have h := algebraRank_alderStrassen_simple F (SplitQuaternions F)
  rw [finrank_eq_of_basis (Catalogue.SplitQuaternions.basis F)] at h
  exact h

end SplitQuaternions.R008053
