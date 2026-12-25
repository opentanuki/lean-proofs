import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.PreprojectiveAlgebrasTypeA

/-! Over every field `F`, multiplication in the preprojective algebra `Π(A_n)` over `F` has tensor
rank at least `n (n + 1) (n + 2) / 6`. The algebra is unital of dimension
`d = n (n + 1) (n + 2) / 6`, so every element is the product of the identity with itself, and the
values of multiplication span the whole algebra. -/

namespace PreprojectiveAlgebrasTypeA.R008037

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in the preprojective algebra `Π(A_n)` over `F` has tensor
rank at least `n (n + 1) (n + 2) / 6`. -/
theorem main (n : ℕ) (F : Type*) [Field F] :
    n * (n + 1) * (n + 2) / 6 ≤ bilinearRank (preprojectiveTypeAMultiplication n F) := by
  have h := finrank_le_algebraRank_of_isUnital
    (F := F) (Catalogue.PreprojectiveAlgebrasTypeA.isUnital n F)
  rw [finrank_eq_of_basis (Catalogue.PreprojectiveAlgebrasTypeA.basis n F)] at h
  exact h

end PreprojectiveAlgebrasTypeA.R008037
