import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.ExtraspecialGroupAlgebras

/-! Over every field, multiplication in `F[G]`, for the extraspecial group `G` of order `p^(2n+1)`
and either sign, has tensor rank at least `p^(2n+1)`. The algebra is unital of dimension `p^(2n+1)`,
so every element is the product of the identity with itself, and the values of multiplication span
the whole algebra. -/

namespace ExtraspecialGroupAlgebras.R006012

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in `F[G]` has tensor rank at least `p^(2n+1)`. -/
theorem main (p n : ℕ) (minus : Bool) [NeZero p] (F : Type*) [Field F] :
    p ^ (2 * n + 1) ≤ bilinearRank (extraspecialPGroupAlgebraMultiplication p n minus F) := by
  have h := finrank_le_algebraRank F (ExtraspecialGroupAlgebras p n minus F)
  rw [finrank_eq_of_basis (ExtraspecialGroupAlgebras.basis p n minus F)] at h
  exact h

end ExtraspecialGroupAlgebras.R006012
