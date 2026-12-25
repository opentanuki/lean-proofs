import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.BorelSubgroupAlgebrasOverFiniteFields
import Catalogue.RankHelpers.BorelSubgroups
/-! Over every nonzero commutative ring, multiplication in `R[B_n(q)]`, for a finite field `K` with
`q` elements, has tensor rank at most `((q - 1)^n q^(n(n-1)/2))²`. One product suffices for each of
the `((q - 1)^n q^(n(n-1)/2))²` pairs of basis elements. -/

namespace BorelSubgroupAlgebrasOverFiniteFields.R006099

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, such as every nonzero
commutative ring, multiplication in `R[B_n(q)]`, for a finite field `K` with `q` elements, has
tensor rank at most `((q - 1)^n q^(n(n-1)/2))²`. -/
theorem main (n : ℕ) (K : Type) [Field K] [Fintype K] {q : ℕ} (hq : Fintype.card K = q) (R : Type*)
    [CommRing R] [StrongRankCondition R] :
    bilinearRank (finiteBorelGroupAlgebraMultiplication n K R) ≤
      ((q - 1) ^ n * q ^ (n * (n - 1) / 2)) ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (finiteBorelGroupAlgebraMultiplication n K R)
  rw [finrank_monoidAlgebra, BorelSubgroupsOverFiniteFields.natCard_eq n K hq] at h
  exact h.trans_eq (by ring)

end BorelSubgroupAlgebrasOverFiniteFields.R006099
