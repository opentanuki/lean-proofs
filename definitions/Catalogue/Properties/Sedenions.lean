import Catalogue.Sedenions
import Catalogue.Properties.Families.CayleyDicksonAlgebras

/-! The properties of the sedenions that the record O000011 asserts. The sedenions over a
commutative ring `R` are the Cayley-Dickson algebra `A_4` over `R`, so each claim is a property
of `A_4` proved for the family.

* The sedenions are unital, flexible, and power-associative over every commutative ring
  (`isUnital`, `isFlexible`, `isPowerAssociative`).
* Over a commutative ring in which `2 ≠ 0` they are neither associative, commutative, nor
  alternative (`not_isAssociative`, `not_isCommutative`, `not_isAlternative`).
* Over every commutative ring, in particular over every field, they are not a division algebra
  (`not_isDivisionAlgebra`). -/

namespace Catalogue

open OpenTanuki Properties

namespace Sedenions

/-- The sedenions are unital, with identity `e_0`, over every commutative ring. -/
theorem isUnital (R : Type*) [CommRing R] : Properties.IsUnital (Sedenions R) :=
  CayleyDicksonAlgebras.isUnital 4 R

/-- The sedenions are flexible over every commutative ring. -/
theorem isFlexible (R : Type*) [CommRing R] : Properties.IsFlexible (Sedenions R) :=
  CayleyDicksonAlgebras.isFlexible (by norm_num) R

/-- The sedenions are power-associative over every commutative ring. -/
theorem isPowerAssociative (R : Type*) [CommRing R] : Properties.IsPowerAssociative (Sedenions R) :=
  CayleyDicksonAlgebras.isPowerAssociative 4 R

/-- The sedenions are not associative over a commutative ring in which `2 ≠ 0`. -/
theorem not_isAssociative {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) :
    ¬Properties.IsAssociative (Sedenions R) :=
  CayleyDicksonAlgebras.not_isAssociative (by norm_num) h2

/-- The sedenions are not commutative over a commutative ring in which `2 ≠ 0`. -/
theorem not_isCommutative {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) :
    ¬Properties.IsCommutative (Sedenions R) :=
  CayleyDicksonAlgebras.not_isCommutative (by norm_num) h2

/-- The sedenions are not alternative over a commutative ring in which `2 ≠ 0`. -/
theorem not_isAlternative {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) :
    ¬Properties.IsAlternative (Sedenions R) :=
  CayleyDicksonAlgebras.not_isAlternative (by norm_num) h2

/-- The sedenions are not a division algebra over any commutative ring, in particular over any
field. -/
theorem not_isDivisionAlgebra (R : Type*) [CommRing R] :
    ¬Properties.IsDivisionAlgebra (Sedenions R) :=
  CayleyDicksonAlgebras.not_isDivisionAlgebra le_rfl R

end Sedenions

end Catalogue
