import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.UnitriangularGroupAlgebrasOverFiniteFields
import Catalogue.RankHelpers.UnitriangularGroups
/-! Over every field, multiplication in `F[UT_n(q)]`, for a finite field `K` with `q` elements, has
tensor rank at least `q^(n(n-1)/2)`. The algebra is unital of dimension `q^(n(n-1)/2)`, so every
element is the product of the identity with itself, and the values of multiplication span the whole
algebra. -/

namespace UnitriangularGroupAlgebrasOverFiniteFields.R006092

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in `F[UT_n(q)]`, for a finite field `K` with `q` elements,
has tensor rank at least `q^(n(n-1)/2)`. -/
theorem main (n : ℕ) (K : Type) [Field K] [Fintype K] {q : ℕ} (hq : Fintype.card K = q) (F : Type*)
    [Field F] :
    q ^ (n * (n - 1) / 2) ≤ bilinearRank (finiteUnitriangularGroupAlgebraMultiplication n K F) := by
  have h := card_le_algebraRank_monoidAlgebra F (UnitriangularGroupsOverFiniteFields n K)
  rw [UnitriangularGroupsOverFiniteFields.natCard_eq n K hq] at h
  exact h

end UnitriangularGroupAlgebrasOverFiniteFields.R006092
