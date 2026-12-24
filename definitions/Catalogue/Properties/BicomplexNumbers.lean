import Catalogue.BicomplexNumbers
import Catalogue.Properties.MulticomplexNumbers

/-! The properties of the bicomplex numbers that the record O000307 asserts. The bicomplex numbers
over a commutative ring `R` are the multicomplex numbers `ℂ_2(R)`, so each claim is a property of
`ℂ_n` proved for every `n`: they are unital, associative, and commutative, not a division algebra
over any commutative ring, since `(i_1 + i_2)(i_1 - i_2) = 0`, semisimple over a field in which
`2 ≠ 0`, and not semisimple over a field in which `2 = 0`. -/

namespace Catalogue

open OpenTanuki Properties

namespace BicomplexNumbers

/-- The bicomplex numbers are unital, with identity `1`, over every commutative ring. -/
theorem isUnital (R : Type*) [CommRing R] : Properties.IsUnital (BicomplexNumbers R) :=
  MulticomplexNumbers.isUnital 2 R

/-- The bicomplex numbers are associative over every commutative ring. -/
theorem isAssociative (R : Type*) [CommRing R] : Properties.IsAssociative (BicomplexNumbers R) :=
  MulticomplexNumbers.isAssociative 2 R

/-- The bicomplex numbers are commutative over every commutative ring. -/
theorem isCommutative (R : Type*) [CommRing R] : Properties.IsCommutative (BicomplexNumbers R) :=
  MulticomplexNumbers.isCommutative 2 R

/-- The bicomplex numbers are not a division algebra over any commutative ring, in particular over
the real numbers. -/
theorem not_isDivisionAlgebra (R : Type*) [CommRing R] :
    ¬Properties.IsDivisionAlgebra (BicomplexNumbers R) :=
  MulticomplexNumbers.not_isDivisionAlgebra le_rfl R

/-- Over a field `K` in which `2 ≠ 0`, the bicomplex numbers are semisimple. -/
theorem isSemisimple {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    Properties.IsSemisimple (BicomplexNumbers K) :=
  MulticomplexNumbers.isSemisimple 2 h2

/-- Over a field `K` in which `2 = 0`, the bicomplex numbers are not semisimple. -/
theorem not_isSemisimple {K : Type*} [Field K] (h2 : (2 : K) = 0) :
    ¬Properties.IsSemisimple (BicomplexNumbers K) :=
  MulticomplexNumbers.not_isSemisimple (by norm_num) h2

end BicomplexNumbers

end Catalogue
