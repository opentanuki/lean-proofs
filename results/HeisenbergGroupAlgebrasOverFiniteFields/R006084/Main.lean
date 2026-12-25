import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.HeisenbergGroupAlgebrasOverFiniteFields
import Catalogue.RankHelpers.HeisenbergGroups
import Catalogue.Properties.Characters.HeisenbergGroups

/-! Over every field, multiplication in `F[H]`, for a finite field `K` with `q` elements, has tensor
rank at least `q^(2n+1)`. The algebra is unital of dimension `q^(2n+1)`, so every element is the
product of the identity with itself, and the values of multiplication span the whole algebra. -/

namespace HeisenbergGroupAlgebrasOverFiniteFields.R006084

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in `F[H]`, for a finite field `K` with `q` elements, has
tensor rank at least `q^(2n+1)`. -/
theorem main (n : ℕ) (K : Type) [Field K] [Fintype K] {q : ℕ} (hq : Fintype.card K = q) (F : Type*)
    [Field F] :
    q ^ (2 * n + 1) ≤ bilinearRank (finiteHeisenbergGroupAlgebraMultiplication n K F) := by
  have h := card_le_algebraRank_monoidAlgebra F (HeisenbergGroupsOverFiniteFields n K)
  rw [HeisenbergGroupsOverFiniteFields.natCard_eq n K hq] at h
  exact h

end HeisenbergGroupAlgebrasOverFiniteFields.R006084
