import OpenTanuki.Algebra.NaiveBounds
import Catalogue.ErdmannSchrollAlgebra

/-! Over every field `F`, the commutator `x y - y x` of the Erdmann-Schroll algebra `A_ES` over `F`
has tensor rank at most `121`: one product for each pair of basis elements of the algebra, which has
dimension `11`. -/

namespace ErdmannSchrollAlgebra.R008014

open OpenTanuki Catalogue Module

/-- Over every field `F`, the commutator `x y - y x` of the Erdmann-Schroll algebra `A_ES` over `F`
has tensor rank at most `121`. -/
theorem main (F : Type*) [Field F] :
    bilinearRank (erdmannSchrollCommutator F) ≤ 11 * 11 := by
  have h := bilinearRank_le_finrank_mul_finrank (erdmannSchrollCommutator F)
  rw [finrank_eq_of_basis (Catalogue.ErdmannSchrollAlgebra.basis F)] at h
  exact h

end ErdmannSchrollAlgebra.R008014
