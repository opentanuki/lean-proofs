import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.ComplexReflectionGroupAlgebras
import Catalogue.RankHelpers.ComplexReflectionGroups
/-! Over every field, multiplication in `F[G(m, p, n)]`, for the complex reflection group
`G(m, p, n)` with `p ∣ m` and `n ≥ 1`, has tensor rank at least `m^n n!/p`. The algebra is unital of
dimension `m^n n!/p`, so every element is the product of the identity with itself, and the values of
multiplication span the whole algebra. -/

namespace ComplexReflectionGroupAlgebras.R006110

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in `F[G(m, p, n)]`, for `p ∣ m` and `n ≥ 1`, has tensor
rank at least `m^n n!/p`. -/
theorem main (m p n : ℕ) [NeZero m] [Fact (p ∣ m)] (hn : 1 ≤ n) (F : Type*) [Field F] :
    m ^ n * n.factorial / p ≤ bilinearRank (complexReflectionGroupAlgebraMultiplication m p n F) :=
      by
  have h := card_le_algebraRank_monoidAlgebra F (ComplexReflectionGroups m p n)
  rw [ComplexReflectionGroups.natCard_eq m p n hn] at h
  exact h

end ComplexReflectionGroupAlgebras.R006110
