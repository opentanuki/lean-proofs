import Catalogue.CliffordAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Algebra.NaiveBounds

/-! The Clifford algebra `Cl_{1,1}` has a basis of 4 blades, so its product has tensor rank at most
16: one product for each pair of basis elements. -/

namespace CliffordAlgebras.R013498
open OpenTanuki Catalogue Module

theorem main (R : Type) [CommRing R] [StrongRankCondition R] :
    OpenTanuki.bilinearRank (Catalogue.cliffordProduct 1 1 R) ≤ 16 := by
  have h := algebraRank_le_finrank_mul_finrank (R := R) (A := CliffordAlgebras 1 1 R)
  rw [finrank_eq_of_basis (CliffordAlgebras.basis 1 1 R)] at h
  norm_num at h
  exact h

end CliffordAlgebras.R013498