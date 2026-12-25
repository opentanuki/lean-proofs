import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.SpecialLinearGroupAlgebrasOverFiniteFields
import Catalogue.RankHelpers.FiniteLinearGroups
/-! Over every field, multiplication in `F[SL_n(q)]`, for `n ≥ 1` and a finite field `K` with `q`
elements, has tensor rank at least `q^(n(n-1)/2) ∏_{i=2}^n (q^i - 1)`. The algebra is unital of
dimension `q^(n(n-1)/2) ∏_{i=2}^n (q^i - 1)`, so every element is the product of the identity with
itself, and the values of multiplication span the whole algebra. -/

namespace SpecialLinearGroupAlgebrasOverFiniteFields.R006072

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in `F[SL_n(q)]`, for `n ≥ 1` and a finite field `K` with
`q` elements, has tensor rank at least `q^(n(n-1)/2) ∏_{i=2}^n (q^i - 1)`. -/
theorem main (n : ℕ) (hn : 1 ≤ n) (K : Type) [Field K] [Fintype K] {q : ℕ} (hq : Fintype.card K = q)
    (F : Type*) [Field F] :
    q ^ (n * (n - 1) / 2) * ∏ i ∈ Finset.Icc 2 n, (q ^ i - 1) ≤
      bilinearRank (finiteSpecialLinearGroupAlgebraMultiplication n K F) := by
  have h := card_le_algebraRank_monoidAlgebra F (SpecialLinearGroupsOverFiniteFields n K)
  rw [SpecialLinearGroupsOverFiniteFields.natCard_eq n hn K hq] at h
  exact h

end SpecialLinearGroupAlgebrasOverFiniteFields.R006072
