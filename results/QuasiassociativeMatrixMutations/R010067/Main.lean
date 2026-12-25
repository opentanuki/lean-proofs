import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Algebra.NaiveBounds
import Catalogue.QuasiassociativeMatrixMutations
import Catalogue.Properties.QuasiassociativeMatrixMutations

/-! Over every field and for every `λ ∈ F`, the commutator of the mutation `M_n(F)^((λ))` of the
full matrix algebra has tensor rank at most `n^4`, the square of the dimension: expanding both
arguments in a basis uses one product for each pair of basis elements. -/

namespace QuasiassociativeMatrixMutations.R010067

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F` and for every `λ ∈ F`, the commutator of `M_n(F)^(λ)` has tensor rank at
most `n ^ 4`. -/
theorem main (n : ℕ) (F : Type*) [Field F] (lam : F) :
    bilinearRank (mutatedMatrixCommutator n F lam) ≤ n ^ 4 := by
  have h := bilinearRank_le_finrank_mul_finrank (mutatedMatrixCommutator n F lam)
  rw [finrank_eq_of_basis (QuasiassociativeMatrixMutations.basis n F lam)] at h
  exact h.trans_eq (by ring)

end QuasiassociativeMatrixMutations.R010067
