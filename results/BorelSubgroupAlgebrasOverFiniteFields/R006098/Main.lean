import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.BorelSubgroupAlgebrasOverFiniteFields
import Catalogue.RankHelpers.BorelSubgroups
/-! Over every field, multiplication in `F[B_n(q)]`, for a finite field `K` with `q` elements, has
tensor rank at least `(q - 1)^n q^(n(n-1)/2)`. The algebra is unital of dimension
`(q - 1)^n q^(n(n-1)/2)`, so every element is the product of the identity with itself, and the
values of multiplication span the whole algebra. -/

namespace BorelSubgroupAlgebrasOverFiniteFields.R006098

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in `F[B_n(q)]`, for a finite field `K` with `q` elements,
has tensor rank at least `(q - 1)^n q^(n(n-1)/2)`. -/
theorem main (n : ℕ) (K : Type) [Field K] [Fintype K] {q : ℕ} (hq : Fintype.card K = q) (F : Type*)
    [Field F] :
    (q - 1) ^ n * q ^ (n * (n - 1) / 2) ≤
      bilinearRank (finiteBorelGroupAlgebraMultiplication n K F) := by
  have h := card_le_algebraRank_monoidAlgebra F (BorelSubgroupsOverFiniteFields n K)
  rw [BorelSubgroupsOverFiniteFields.natCard_eq n K hq] at h
  exact h

end BorelSubgroupAlgebrasOverFiniteFields.R006098
