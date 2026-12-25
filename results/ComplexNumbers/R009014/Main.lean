import Catalogue.RankHelpers.ResidueFieldTransfer
import Catalogue.ComplexNumbers

/-! Over every nonzero commutative ring `R`, complex multiplication in `R[i]/(i^2 + 1)`
has tensor rank at least `2`. The algebra is unital with the basis `1, i`; over a field the
products with the identity give every element, and over a nonzero commutative ring the same bound
follows by reducing the coefficients to the residue field of a maximal ideal. -/

namespace ComplexNumbers.R009014

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every nonzero commutative ring `R`, multiplication in `R[i]/(i^2 + 1)` has
tensor rank at least `2`, the size of the basis `1, i`, because `1` is an identity. -/
theorem main (R : Type*) [CommRing R] [Nontrivial R] :
    haveI := Module.Free.of_basis (ComplexNumbers.basis R)
    haveI := Module.Finite.of_basis (ComplexNumbers.basis R)
    2 ≤ bilinearRank (complexMultiplication R) := by
  have := Module.Free.of_basis (ComplexNumbers.basis R)
  have := Module.Finite.of_basis (ComplexNumbers.basis R)
  exact le_algebraRank_of_left_unit (ComplexNumbers.basis R) 1 one_mul

end ComplexNumbers.R009014
