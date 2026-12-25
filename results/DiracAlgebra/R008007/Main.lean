import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.DiracAlgebra

/-! Over every field `F`, multiplication in the Dirac algebra `Cl_{1,3}(F)` has tensor rank at least
`16`. The algebra is unital of dimension `16`, so every element is the product of the identity with
itself, and the values of multiplication span the whole algebra. -/

namespace DiracAlgebra.R008007

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in the Dirac algebra `Cl_{1,3}(F)` has tensor rank at least
`16`. -/
theorem main (F : Type*) [Field F] :
    16 ≤ bilinearRank (diracAlgebraProduct F) := by
  have h := finrank_le_algebraRank_of_isUnital (F := F) (Catalogue.DiracAlgebra.isUnital F)
  rw [finrank_eq_of_basis (Catalogue.DiracAlgebra.basis F)] at h
  exact h

end DiracAlgebra.R008007
