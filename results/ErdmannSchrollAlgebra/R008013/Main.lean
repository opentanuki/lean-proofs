import OpenTanuki.Algebra.NaiveBounds
import Catalogue.ErdmannSchrollAlgebra

/-! Over every field `F`, multiplication in the Erdmann-Schroll algebra `A_ES` over `F` has tensor
rank at most `121`: one product for each pair of basis elements of the algebra, which has dimension
`11`. -/

namespace ErdmannSchrollAlgebra.R008013

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in the Erdmann-Schroll algebra `A_ES` over `F` has tensor
rank at most `121`. -/
theorem main (F : Type*) [Field F] :
    bilinearRank (erdmannSchrollMultiplication F) ≤ 11 * 11 := by
  have h := algebraRank_le_finrank_mul_finrank (R := F) (A := ErdmannSchrollAlgebra F)
  rw [finrank_eq_of_basis (Catalogue.ErdmannSchrollAlgebra.basis F)] at h
  exact h

end ErdmannSchrollAlgebra.R008013
