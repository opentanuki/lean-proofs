import OpenTanuki.Algebra.NaiveBounds
import Catalogue.IncidenceAlgebrasPreorders
import Catalogue.RankHelpers.IncidenceAlgebrasPreorders
/-! Over every field `F`, multiplication in the incidence algebra `I(B_n, F)` of the Boolean
lattice `B_n` of subsets of `{1, …, n}` has tensor rank at most `9^n`: expanding both factors in the
basis `e_{S,T}`, `S ⊆ T`, of size `3^n` writes the product with one multiplication for each pair of
basis elements. -/

namespace IncidenceAlgebrasPreorders.R009076

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, multiplication in the incidence algebra of the Boolean lattice of
subsets of `{1, …, n}` has tensor rank at most `(3^n)² = 9^n`. -/
theorem main (n : ℕ) (F : Type*) [Field F] :
    bilinearRank (booleanLatticeIncidenceMultiplication n F) ≤ 9 ^ n := by
  have h := algebraRank_le_finrank_mul_finrank (R := F) (A := IncidenceAlgebrasPreorders (2 ^ n) (IncidenceAlgebrasPreorders.subsetRel n)
      (IncidenceAlgebrasPreorders.subsetRel_refl n) (IncidenceAlgebrasPreorders.subsetRel_trans n) F)
  have hdim : finrank F (IncidenceAlgebrasPreorders (2 ^ n) (IncidenceAlgebrasPreorders.subsetRel n)
      (IncidenceAlgebrasPreorders.subsetRel_refl n) (IncidenceAlgebrasPreorders.subsetRel_trans n) F) = 3 ^ n := by
    rw [finrank_eq_of_basis (IncidenceAlgebrasPreorders.basis _ _ _ _ F)]
    exact IncidenceAlgebrasPreorders.length_pairs_subsetRel n
  exact h.trans_eq (by rw [hdim, ← mul_pow]; norm_num)

end IncidenceAlgebrasPreorders.R009076
