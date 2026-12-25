import OpenTanuki.Algebra.LocalRank
import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.DiracAlgebra

/-! Over every field `F` of characteristic other than `2`, multiplication in the Dirac algebra
`Cl_{1,3}(F)` has tensor rank at least `31`. The algebra is simple of dimension `16`, so it has
exactly one maximal two-sided ideal, and the Alder-Strassen theorem bounds the rank by `2 n - 1` for
an associative algebra of dimension `n` with one maximal two-sided ideal. -/

namespace DiracAlgebra.R008008

open OpenTanuki Catalogue Module

/-- Over every field `F` of characteristic other than `2`, multiplication in the Dirac algebra
`Cl_{1,3}(F)` has tensor rank at least `31`. -/
theorem main (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) :
    2 * 16 - 1 ≤ bilinearRank (diracAlgebraProduct F) := by
  have : IsSimpleRing (DiracAlgebra F) := Catalogue.DiracAlgebra.isSimple F h2
  have h := algebraRank_alderStrassen_simple F (DiracAlgebra F)
  rw [finrank_eq_of_basis (Catalogue.DiracAlgebra.basis F)] at h
  exact h

end DiracAlgebra.R008008
