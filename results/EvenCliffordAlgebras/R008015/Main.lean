import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.EvenCliffordAlgebras

/-! Over every field `F`, multiplication in the even Clifford algebra `Cl⁺_{p,q,r}(F)` has tensor
rank at least `2 ^ (p + q + r - 1)`. The algebra is unital of dimension `2 ^ (p + q + r - 1)`, so
every element is the product of the identity with itself, and the values of multiplication span the
whole algebra. -/

namespace EvenCliffordAlgebras.R008015

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in the even Clifford algebra `Cl⁺_{p,q,r}(F)` has tensor
rank at least `2 ^ (p + q + r - 1)`. -/
theorem main (p q r : ℕ) (F : Type*) [Field F] :
    2 ^ (p + q + r - 1) ≤ bilinearRank (evenCliffordProduct p q r F) := by
  have h := finrank_le_algebraRank_of_isUnital
    (F := F) (Catalogue.EvenCliffordAlgebras.isUnital p q r F)
  rw [finrank_eq_of_basis (Catalogue.EvenCliffordAlgebras.basis p q r F)] at h
  exact h

end EvenCliffordAlgebras.R008015
