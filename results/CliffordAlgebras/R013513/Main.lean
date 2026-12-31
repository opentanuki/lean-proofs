import Catalogue.CliffordAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Algebra.NaiveBounds

/-! The Clifford algebra `Cl_{3,0}` has a basis of 8 blades, so its product has tensor rank at most
64: one product for each pair of basis elements. -/

namespace CliffordAlgebras.R013513
open OpenTanuki Catalogue Module

theorem main (R : Type) [CommRing R] [StrongRankCondition R] :
    OpenTanuki.bilinearRank (Catalogue.cliffordProduct 3 0 R) ≤ 64 := by
  have h := algebraRank_le_finrank_mul_finrank (R := R) (A := CliffordAlgebras 3 0 R)
  rw [finrank_eq_of_basis (CliffordAlgebras.basis 3 0 R)] at h
  norm_num at h
  exact h

end CliffordAlgebras.R013513