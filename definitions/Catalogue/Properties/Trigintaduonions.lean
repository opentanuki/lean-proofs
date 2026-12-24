import Catalogue.Trigintaduonions
import Catalogue.Properties.Families.CayleyDicksonAlgebras

/-! The properties of the trigintaduonions that the record O000012 asserts. The trigintaduonions
over a commutative ring `R` are the Cayley-Dickson algebra `A_5` over `R`, so each claim is a
property of `A_5` proved for the family.

* The trigintaduonions are unital, flexible, and power-associative over every commutative ring
  (`isUnital`, `isFlexible`, `isPowerAssociative`).
* Over a commutative ring in which `2 ≠ 0` they are neither associative, commutative, nor
  alternative (`not_isAssociative`, `not_isCommutative`, `not_isAlternative`).
* Over every commutative ring, in particular over every field, they are not a division algebra
  (`not_isDivisionAlgebra`). -/

namespace Catalogue

open OpenTanuki Properties

namespace Trigintaduonions

/-- The trigintaduonions are unital, with identity `e_0`, over every commutative ring. -/
theorem isUnital (R : Type*) [CommRing R] : Properties.IsUnital (Trigintaduonions R) :=
  CayleyDicksonAlgebras.isUnital 5 R

/-- The trigintaduonions are flexible over every commutative ring. -/
theorem isFlexible (R : Type*) [CommRing R] : Properties.IsFlexible (Trigintaduonions R) :=
  CayleyDicksonAlgebras.isFlexible (by norm_num) R

/-- The trigintaduonions are power-associative over every commutative ring. -/
theorem isPowerAssociative (R : Type*) [CommRing R] :
    Properties.IsPowerAssociative (Trigintaduonions R) :=
  CayleyDicksonAlgebras.isPowerAssociative 5 R

/-- The trigintaduonions are not associative over a commutative ring in which `2 ≠ 0`. -/
theorem not_isAssociative {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) :
    ¬Properties.IsAssociative (Trigintaduonions R) :=
  CayleyDicksonAlgebras.not_isAssociative (by norm_num) h2

/-- The trigintaduonions are not commutative over a commutative ring in which `2 ≠ 0`. -/
theorem not_isCommutative {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) :
    ¬Properties.IsCommutative (Trigintaduonions R) :=
  CayleyDicksonAlgebras.not_isCommutative (by norm_num) h2

/-- The trigintaduonions are not alternative over a commutative ring in which `2 ≠ 0`. -/
theorem not_isAlternative {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) :
    ¬Properties.IsAlternative (Trigintaduonions R) :=
  CayleyDicksonAlgebras.not_isAlternative (by norm_num) h2

/-- The trigintaduonions are not a division algebra over any commutative ring, in particular over
any field. -/
theorem not_isDivisionAlgebra (R : Type*) [CommRing R] :
    ¬Properties.IsDivisionAlgebra (Trigintaduonions R) :=
  CayleyDicksonAlgebras.not_isDivisionAlgebra (by norm_num) R

end Trigintaduonions

end Catalogue
