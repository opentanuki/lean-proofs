import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.GroupAlgebras

/-! Over every field, multiplication in `F[G]`, for the extraspecial group `G` of order `p^(2m+1)`
and exponent `p`, has tensor rank at least `p^(2m+1)`. The algebra is unital of dimension
`p^(2m+1)`, so every element is the product of the identity with itself, and the values of
multiplication span the whole algebra. -/

namespace GroupAlgebras.R006064

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in `F[G]` has tensor rank at least `p^(2m+1)`. -/
theorem main (p m : ℕ) [Fact p.Prime] (hp : p ≠ 2) (hm : 0 < m) (F : Type*) [Field F] :
    p ^ (2 * m + 1) ≤ bilinearRank (extraspecialGroupAlgebraMultiplication p m hp hm F) := by
  have h := finrank_le_algebraRank F (GroupAlgebras (ExtraspecialGroup p m) F)
  rw
    [finrank_eq_of_basis
      (GroupAlgebras.basis (ExtraspecialGroup p m) F (ExtraspecialGroup.order p m))] at h
  exact h

end GroupAlgebras.R006064
