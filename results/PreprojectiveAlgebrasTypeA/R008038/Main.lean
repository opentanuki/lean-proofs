import OpenTanuki.Algebra.NaiveBounds
import Catalogue.PreprojectiveAlgebrasTypeA

/-! Over every field `F`, multiplication in the preprojective algebra `Π(A_n)` over `F` has tensor
rank at most `d²`: one product for each pair of basis elements of the algebra, which has dimension
`d = n (n + 1) (n + 2) / 6`. -/

namespace PreprojectiveAlgebrasTypeA.R008038

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in the preprojective algebra `Π(A_n)` over `F` has tensor
rank at most `d²`. -/
theorem main (n : ℕ) (F : Type*) [Field F] :
    bilinearRank (preprojectiveTypeAMultiplication n F) ≤
      (n * (n + 1) * (n + 2) / 6) * (n * (n + 1) * (n + 2) / 6) := by
  have h := algebraRank_le_finrank_mul_finrank (R := F) (A := PreprojectiveAlgebrasTypeA n F)
  rw [finrank_eq_of_basis (Catalogue.PreprojectiveAlgebrasTypeA.basis n F)] at h
  exact h

end PreprojectiveAlgebrasTypeA.R008038
