import OpenTanuki.Algebra.NaiveBounds
import Catalogue.TetrahedralNicholsAlgebra

/-! Over every field `F`, the commutator `x y - y x` of the tetrahedral Nichols algebra `𝓑` over `F`
has tensor rank at most `5184`: one product for each pair of basis elements of the algebra, which
has dimension `72`. -/

namespace TetrahedralNicholsAlgebra.R008063

open OpenTanuki Catalogue Module

/-- Over every field `F`, the commutator `x y - y x` of the tetrahedral Nichols algebra `𝓑` over `F`
has tensor rank at most `5184`. -/
theorem main (F : Type*) [Field F] :
    bilinearRank (tetrahedralNicholsCommutator F) ≤ 72 * 72 := by
  have h := bilinearRank_le_finrank_mul_finrank (tetrahedralNicholsCommutator F)
  rw [finrank_eq_of_basis (Catalogue.TetrahedralNicholsAlgebra.basis F)] at h
  exact h

end TetrahedralNicholsAlgebra.R008063
