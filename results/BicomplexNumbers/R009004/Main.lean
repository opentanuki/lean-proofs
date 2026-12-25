import Catalogue.RankHelpers.ResidueFieldTransfer
import Catalogue.BicomplexNumbers

/-! Over every nonzero commutative ring `R`, bicomplex multiplication has tensor rank at
least `4`. The bicomplex numbers are a unital algebra with a basis of size `4`; over a field the
products with the identity give every element, and over a nonzero commutative ring the same
bound follows by reducing the coefficients to the residue field of a maximal ideal. -/

namespace BicomplexNumbers.R009004

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every nonzero commutative ring `R`, bicomplex multiplication has tensor rank
at least `4`, the size of the basis `1, i₁, i₂, j`, because `1` is an identity. -/
theorem main (R : Type*) [CommRing R] [Nontrivial R] :
    4 ≤ bilinearRank (bicomplexMultiplication R) := by
  exact le_algebraRank_of_left_unit (BicomplexNumbers.basis R) 1 one_mul

end BicomplexNumbers.R009004
