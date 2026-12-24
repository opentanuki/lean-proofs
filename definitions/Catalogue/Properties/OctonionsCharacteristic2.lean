import Catalogue.OctonionsCharacteristic2
import Catalogue.Properties.SplitOctonions

/-! The properties of the octonions in characteristic 2 that the record O000005 asserts. Over a
field of characteristic 2 the structure constants of the record's product are those of the split
octonions, so the two algebras are isomorphic by the identity on coordinates
(`splitOctonionsEquiv`), and each claim is a property of the split octonions over a nonzero ring:
the algebra is unital and alternative, and it is neither associative, commutative, nor a division
algebra. -/

namespace Catalogue

open OpenTanuki Properties

namespace OctonionsCharacteristic2

variable (F : Type*) [Field F] [CharP F 2]

/-- Over a field of characteristic 2, the octonions in characteristic 2 are the split octonions:
the identity on coordinates is an isomorphism. -/
def splitOctonionsEquiv : OctonionsCharacteristic2 F ≃+* SplitOctonions F :=
  StructAlg.ringEquivOfEq tensor_eq_splitOctonions

/-- The octonions in characteristic 2 are unital, with identity `e_1 + e_2`. -/
theorem isUnital : Properties.IsUnital (OctonionsCharacteristic2 F) :=
  (isUnital_congr (splitOctonionsEquiv F).toMulEquiv).2 (SplitOctonions.isUnital F)

/-- The octonions in characteristic 2 are not associative. -/
theorem not_isAssociative : ¬Properties.IsAssociative (OctonionsCharacteristic2 F) := by
  rw [isAssociative_congr (splitOctonionsEquiv F).toMulEquiv]
  exact SplitOctonions.not_isAssociative F

/-- The octonions in characteristic 2 are alternative. -/
theorem isAlternative : Properties.IsAlternative (OctonionsCharacteristic2 F) :=
  (isAlternative_congr (splitOctonionsEquiv F).toMulEquiv).2 (SplitOctonions.isAlternative F)

/-- The octonions in characteristic 2 are not commutative. -/
theorem not_isCommutative : ¬Properties.IsCommutative (OctonionsCharacteristic2 F) := by
  rw [isCommutative_congr (splitOctonionsEquiv F).toMulEquiv]
  exact SplitOctonions.not_isCommutative F

/-- The octonions in characteristic 2 are not a division algebra. -/
theorem not_isDivisionAlgebra : ¬Properties.IsDivisionAlgebra (OctonionsCharacteristic2 F) := by
  rw [isDivisionAlgebra_congr (splitOctonionsEquiv F).toMulEquiv]
  exact SplitOctonions.not_isDivisionAlgebra F

end OctonionsCharacteristic2

end Catalogue
