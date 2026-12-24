import Catalogue.ProjectiveGeometricAlgebra
import Catalogue.Properties.DegenerateCliffordAlgebras

/-! The properties of projective geometric algebra `Cl_{3,0,1}(R)` that the record O000345
asserts.

* Projective geometric algebra is unital, with identity `1 = e_∅` (`isUnital`), and associative
  (`isAssociative`), over every commutative ring.
* It is not commutative over every commutative ring in which `2 ≠ 0` (`not_isCommutative`), and
  commutative over every commutative ring in which `2 = 0` (`isCommutative_of_two_eq_zero`).
* It is not a division algebra over any nonzero commutative ring (`not_isDivisionAlgebra`), since
  `e_0 e_0 = 0`.
* It is neither simple (`not_isSimple`) nor semisimple (`not_isSemisimple`) over any nonzero
  commutative ring, in particular over any field.

Projective geometric algebra is the degenerate Clifford algebra `Cl_{3,0,1}(R)`, whose null
generator `e_0` comes first, so these properties are those of
`Catalogue.Properties.DegenerateCliffordAlgebras` with `r = 1`. -/

namespace Catalogue

open OpenTanuki Properties

namespace ProjectiveGeometricAlgebra

/-- Projective geometric algebra is unital: `1 = e_∅` is a two-sided identity. -/
theorem isUnital (R : Type*) [CommRing R] : Properties.IsUnital (ProjectiveGeometricAlgebra R) :=
  DegenerateCliffordAlgebras.isUnital 3 0 1 R

/-- Projective geometric algebra is associative, over every commutative ring. -/
theorem isAssociative (R : Type*) [CommRing R] : IsAssociative (ProjectiveGeometricAlgebra R) :=
  DegenerateCliffordAlgebras.isAssociative 3 0 1 R

/-- Projective geometric algebra is not commutative over every commutative ring in which
`2 ≠ 0`: two distinct generators anticommute. -/
theorem not_isCommutative {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) :
    ¬IsCommutative (ProjectiveGeometricAlgebra R) :=
  DegenerateCliffordAlgebras.not_isCommutative (by norm_num) h2

/-- Projective geometric algebra is commutative over every commutative ring in which `2 = 0`, such
as a ring of characteristic `2`. -/
theorem isCommutative_of_two_eq_zero {R : Type*} [CommRing R] (h2 : (2 : R) = 0) :
    IsCommutative (ProjectiveGeometricAlgebra R) :=
  DegenerateCliffordAlgebras.isCommutative_of_two_eq_zero 3 0 1 h2

/-- Projective geometric algebra is not a division algebra over any nonzero commutative ring: the
generator `e_0` is nonzero and `e_0 e_0 = 0`. -/
theorem not_isDivisionAlgebra (R : Type*) [CommRing R] [Nontrivial R] :
    ¬IsDivisionAlgebra (ProjectiveGeometricAlgebra R) :=
  Blade.not_isDivisionAlgebra_of_square_zero _ (DegenerateCliffordAlgebras.square_zero le_rfl R)
    DegenerateCliffordAlgebras.tensor_eq

/-- Projective geometric algebra is not simple over any nonzero commutative ring, in particular
over any field. -/
theorem not_isSimple (R : Type*) [CommRing R] [Nontrivial R] :
    ¬IsSimple (ProjectiveGeometricAlgebra R) :=
  DegenerateCliffordAlgebras.not_isSimple le_rfl R

/-- Projective geometric algebra is not semisimple over any nonzero commutative ring, in
particular over any field. -/
theorem not_isSemisimple (R : Type*) [CommRing R] [Nontrivial R] :
    ¬IsSemisimple (ProjectiveGeometricAlgebra R) :=
  DegenerateCliffordAlgebras.not_isSemisimple le_rfl R

end ProjectiveGeometricAlgebra

end Catalogue
