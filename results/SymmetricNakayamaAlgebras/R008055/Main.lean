import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.SymmetricNakayamaAlgebras

/-! Over every field `F`, multiplication in the symmetric Nakayama algebra `N(r, m)` over `F` has
tensor rank at least `r * (m * r + 1)`. The algebra is unital of dimension `r (m r + 1)`, so every
element is the product of the identity with itself, and the values of multiplication span the whole
algebra. -/

namespace SymmetricNakayamaAlgebras.R008055

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in the symmetric Nakayama algebra `N(r, m)` over `F` has
tensor rank at least `r * (m * r + 1)`. -/
theorem main (r m : ℕ) (F : Type*) [Field F] :
    r * (m * r + 1) ≤ bilinearRank (symmetricNakayamaMultiplication r m F) := by
  have h := finrank_le_algebraRank_of_isUnital
    (F := F) (Catalogue.SymmetricNakayamaAlgebras.isUnital r m F)
  rw [finrank_eq_of_basis (Catalogue.SymmetricNakayamaAlgebras.basis r m F)] at h
  exact h

end SymmetricNakayamaAlgebras.R008055
