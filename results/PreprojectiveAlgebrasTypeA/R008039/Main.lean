import OpenTanuki.Algebra.NaiveBounds
import Catalogue.PreprojectiveAlgebrasTypeA

/-! Over every field `F`, the commutator `x y - y x` of the preprojective algebra `Π(A_n)` over `F`
has tensor rank at most `d²`: one product for each pair of basis elements of the algebra, which has
dimension `d = n (n + 1) (n + 2) / 6`. -/

namespace PreprojectiveAlgebrasTypeA.R008039

open OpenTanuki Catalogue Module

/-- Over every field `F`, the commutator `x y - y x` of the preprojective algebra `Π(A_n)` over `F`
has tensor rank at most `d²`. -/
theorem main (n : ℕ) (F : Type*) [Field F] :
    bilinearRank (preprojectiveTypeACommutator n F) ≤
      (n * (n + 1) * (n + 2) / 6) * (n * (n + 1) * (n + 2) / 6) := by
  have h := bilinearRank_le_finrank_mul_finrank (preprojectiveTypeACommutator n F)
  rw [finrank_eq_of_basis (Catalogue.PreprojectiveAlgebrasTypeA.basis n F)] at h
  exact h

end PreprojectiveAlgebrasTypeA.R008039
