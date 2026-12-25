import Catalogue.RankHelpers.ResidueFieldTransfer
import Catalogue.MulticomplexNumbers

/-! Over every nonzero commutative ring `R`, multiplication in the multicomplex numbers
`ℂ_n(R) = R[i_1, …, i_n]/(i_1^2 + 1, …, i_n^2 + 1)` has tensor rank at least `2^n`. The algebra is
unital with a basis of size `2^n`; over a field the products with the identity give every
element, and over a nonzero commutative ring the same bound follows by reducing the coefficients
to the residue field of a maximal ideal. -/

namespace MulticomplexNumbers.R009052

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every nonzero commutative ring `R`, multiplication in `ℂ_n(R)` has tensor rank
at least `2^n`, the size of the basis `e_S`, because `e_∅ = 1` is an identity. -/
theorem main (n : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    2 ^ n ≤ bilinearRank (multicomplexMultiplication n R) := by
  exact le_algebraRank_of_left_unit (MulticomplexNumbers.basis n R) 1 one_mul

end MulticomplexNumbers.R009052
