import Catalogue.MotorAlgebra
import Catalogue.Properties.EvenCliffordAlgebras
import Catalogue.Properties.DegenerateCliffordAlgebras

/-! The properties of the motor algebra `Cl⁺_{3,0,1}(R)` that the record O000346 asserts.

* The motor algebra is unital, with identity `1 = e_∅` (`isUnital`), and associative
  (`isAssociative`), over every commutative ring.
* It is not commutative over every commutative ring in which `2 ≠ 0` (`not_isCommutative`), and
  commutative over every commutative ring in which `2 = 0` (`isCommutative_of_two_eq_zero`).
* It is not a division algebra over any nonzero commutative ring (`not_isDivisionAlgebra`), since
  the pseudoscalar `e_{0123}` is nonzero and `e_{0123} e_{0123} = 0`.
* It is neither simple (`not_isSimple`) nor semisimple (`not_isSemisimple`) over any nonzero
  commutative ring, in particular over any field.

The motor algebra is the even Clifford algebra `Cl⁺_{3,0,1}(R)`, so the first four properties are
those of `Catalogue.Properties.EvenCliffordAlgebras`. The pseudoscalar `e_{0123}`, the seventh
basis element counting from `0`, contains the null generator `e_0`, so `e_{0123} x e_{0123} = 0`
for every `x` (`Blade.basis_mul_mul_basis_eq_zero_even`), which rules out simplicity,
semisimplicity, and the division property. -/

namespace Catalogue

open OpenTanuki Properties

namespace MotorAlgebra

/-- The motor algebra is unital: `1 = e_∅` is a two-sided identity. -/
theorem isUnital (R : Type*) [CommRing R] : Properties.IsUnital (MotorAlgebra R) :=
  EvenCliffordAlgebras.isUnital 3 0 1 R

/-- The motor algebra is associative, over every commutative ring. -/
theorem isAssociative (R : Type*) [CommRing R] : IsAssociative (MotorAlgebra R) :=
  EvenCliffordAlgebras.isAssociative 3 0 1 R

/-- The motor algebra is not commutative over every commutative ring in which `2 ≠ 0`: the
bivectors `e_{03}` and `e_{13}`, whose common generator `e_3` squares to `1`, anticommute. -/
theorem not_isCommutative {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) :
    ¬IsCommutative (MotorAlgebra R) :=
  EvenCliffordAlgebras.not_isCommutative (by norm_num) (by norm_num) h2

/-- The motor algebra is commutative over every commutative ring in which `2 = 0`, such as a ring
of characteristic `2`. -/
theorem isCommutative_of_two_eq_zero {R : Type*} [CommRing R] (h2 : (2 : R) = 0) :
    IsCommutative (MotorAlgebra R) :=
  EvenCliffordAlgebras.isCommutative_of_two_eq_zero 3 0 1 h2

/-- The pseudoscalar `e_{0123}`, the basis element with index `7`, contains the null generator
`e_0`. -/
theorem testBit_pseudoscalar : (Blade.even (3 + 0 + 1) 7).testBit 0 = true := by
  decide +kernel

/-- The motor algebra is not a division algebra over any nonzero commutative ring: the
pseudoscalar `e_{0123}` is nonzero and `e_{0123} e_{0123} = 0`. -/
theorem not_isDivisionAlgebra (R : Type*) [CommRing R] [Nontrivial R] :
    ¬IsDivisionAlgebra (MotorAlgebra R) :=
  Blade.not_isDivisionAlgebra_even _ (DegenerateCliffordAlgebras.square_zero le_rfl R) 7
    testBit_pseudoscalar EvenCliffordAlgebras.tensor_eq

/-- The motor algebra is not simple over any nonzero commutative ring, in particular over any
field. -/
theorem not_isSimple (R : Type*) [CommRing R] [Nontrivial R] : ¬IsSimple (MotorAlgebra R) :=
  Blade.not_isSimple_even _ (DegenerateCliffordAlgebras.square_zero le_rfl R) 7
    testBit_pseudoscalar EvenCliffordAlgebras.tensor_eq

/-- The motor algebra is not semisimple over any nonzero commutative ring, in particular over any
field. -/
theorem not_isSemisimple (R : Type*) [CommRing R] [Nontrivial R] :
    ¬IsSemisimple (MotorAlgebra R) :=
  Blade.not_isSemisimple_even _ (DegenerateCliffordAlgebras.square_zero le_rfl R) 7
    testBit_pseudoscalar EvenCliffordAlgebras.tensor_eq _ _ _

end MotorAlgebra

end Catalogue
