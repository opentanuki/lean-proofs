import Catalogue.Octonions
import Catalogue.Properties.Families.CayleyDicksonAlgebras

/-! The properties of the octonions that the record O000010 asserts. The octonions over a
commutative ring `R` are the Cayley-Dickson algebra `A_3` over `R`, so each claim is a property of
`A_3` proved for the family.

* The octonions are unital and alternative over every commutative ring (`isUnital`,
  `isAlternative`).
* Over a commutative ring in which `2 ≠ 0` they are neither associative nor commutative
  (`not_isAssociative`, `not_isCommutative`), and over one in which `2 = 0` they are both
  (`isAssociative_of_two_eq_zero`, `isCommutative_of_two_eq_zero`).
* Over every formally real field, such as the real numbers, they are a division algebra
  (`isDivisionAlgebra`). -/

namespace Catalogue

open OpenTanuki Properties

namespace Octonions

/-- The octonions are unital, with identity `e_0`, over every commutative ring. -/
theorem isUnital (R : Type*) [CommRing R] : Properties.IsUnital (Octonions R) :=
  CayleyDicksonAlgebras.isUnital 3 R

/-- The octonions are alternative over every commutative ring. -/
theorem isAlternative (R : Type*) [CommRing R] : Properties.IsAlternative (Octonions R) :=
  CayleyDicksonAlgebras.isAlternative le_rfl R

/-- The octonions are not associative over a commutative ring in which `2 ≠ 0`. -/
theorem not_isAssociative {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) :
    ¬Properties.IsAssociative (Octonions R) :=
  CayleyDicksonAlgebras.not_isAssociative le_rfl h2

/-- The octonions are not commutative over a commutative ring in which `2 ≠ 0`. -/
theorem not_isCommutative {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) :
    ¬Properties.IsCommutative (Octonions R) :=
  CayleyDicksonAlgebras.not_isCommutative (by norm_num) h2

/-- The octonions are associative over a commutative ring in which `2 = 0`. -/
theorem isAssociative_of_two_eq_zero {R : Type*} [CommRing R] (h2 : (2 : R) = 0) :
    Properties.IsAssociative (Octonions R) :=
  CayleyDicksonAlgebras.isAssociative_of_two_eq_zero 3 h2

/-- The octonions are commutative over a commutative ring in which `2 = 0`. -/
theorem isCommutative_of_two_eq_zero {R : Type*} [CommRing R] (h2 : (2 : R) = 0) :
    Properties.IsCommutative (Octonions R) :=
  CayleyDicksonAlgebras.isCommutative_of_two_eq_zero 3 h2

/-- The octonions are a division algebra over every formally real field, such as the real
numbers. -/
theorem isDivisionAlgebra (F : Type*) [Field F] [IsFormallyReal F] :
    Properties.IsDivisionAlgebra (Octonions F) :=
  CayleyDicksonAlgebras.isDivisionAlgebra le_rfl F

end Octonions

end Catalogue
