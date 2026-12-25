import OpenTanuki.Algebra.NaiveBounds
import Catalogue.IncidenceAlgebrasPreorders
import Catalogue.RankHelpers.IncidenceAlgebrasPreorders
/-! Over every field `F`, multiplication in the incidence algebra `I(B_n, F)` of the Boolean
lattice `B_n` of subsets of `{1, …, n}` has tensor rank at least `3^n`. The algebra has the basis
`e_{S,T}` for `S ⊆ T`, and there are `3^n` such pairs, since each element of `{1, …, n}` lies in
neither set, in `T` only, or in both. The algebra is unital, so the products with the identity give
every element, and the values of the product span the whole algebra. -/

namespace IncidenceAlgebrasPreorders.R009075

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, multiplication in the incidence algebra of the Boolean lattice of
subsets of `{1, …, n}`, of dimension `3^n`, has tensor rank at least `3^n`. -/
theorem main (n : ℕ) (F : Type*) [Field F] :
    3 ^ n ≤ bilinearRank (booleanLatticeIncidenceMultiplication n F) := by
  have h := finrank_le_algebraRank F (IncidenceAlgebrasPreorders (2 ^ n) (IncidenceAlgebrasPreorders.subsetRel n)
      (IncidenceAlgebrasPreorders.subsetRel_refl n) (IncidenceAlgebrasPreorders.subsetRel_trans n) F)
  have hdim : finrank F (IncidenceAlgebrasPreorders (2 ^ n) (IncidenceAlgebrasPreorders.subsetRel n)
      (IncidenceAlgebrasPreorders.subsetRel_refl n) (IncidenceAlgebrasPreorders.subsetRel_trans n) F) = 3 ^ n := by
    rw [finrank_eq_of_basis (IncidenceAlgebrasPreorders.basis _ _ _ _ F)]
    exact IncidenceAlgebrasPreorders.length_pairs_subsetRel n
  rw [hdim] at h
  exact h

end IncidenceAlgebrasPreorders.R009075
