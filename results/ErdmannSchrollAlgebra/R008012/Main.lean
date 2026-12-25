import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.ErdmannSchrollAlgebra

/-! Over every field `F`, multiplication in the Erdmann-Schroll algebra `A_ES` over `F` has tensor
rank at least `11`. The algebra is unital of dimension `11`, so every element is the product of the
identity with itself, and the values of multiplication span the whole algebra. -/

namespace ErdmannSchrollAlgebra.R008012

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in the Erdmann-Schroll algebra `A_ES` over `F` has tensor
rank at least `11`. -/
theorem main (F : Type*) [Field F] :
    11 ≤ bilinearRank (erdmannSchrollMultiplication F) := by
  have h := finrank_le_algebraRank_of_isUnital (F := F) (Catalogue.ErdmannSchrollAlgebra.isUnital F)
  rw [finrank_eq_of_basis (Catalogue.ErdmannSchrollAlgebra.basis F)] at h
  exact h

end ErdmannSchrollAlgebra.R008012
