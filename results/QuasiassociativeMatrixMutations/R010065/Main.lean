import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Algebra.NaiveBounds
import Catalogue.QuasiassociativeMatrixMutations
import Catalogue.Properties.QuasiassociativeMatrixMutations

/-! Over every field `F` and for every `λ ∈ F`, the product `X ·_λ Y := λ XY + (1 - λ) YX` of the
mutation `M_n(F)^((λ))` of the full matrix algebra has tensor rank at least `n^2`. The identity
matrix is a two-sided unit of this product, so its values span the algebra, whose dimension is
`n^2`. -/

namespace QuasiassociativeMatrixMutations.R010065

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F` and for every `λ ∈ F`, the product of the mutation `M_n(F)^(λ)` has tensor
rank at least `n ^ 2`. -/
theorem main (n : ℕ) (F : Type*) [Field F] (lam : F) :
    n ^ 2 ≤ bilinearRank (mutatedMatrixProduct n F lam) := by
  have h := finrank_le_algebraRank_of_isUnital (F := F) (QuasiassociativeMatrixMutations.isUnital n F lam)
  rw [finrank_eq_of_basis (QuasiassociativeMatrixMutations.basis n F lam)] at h
  rw [sq]
  exact h

end QuasiassociativeMatrixMutations.R010065
