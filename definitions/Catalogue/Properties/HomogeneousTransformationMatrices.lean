import Catalogue.HomogeneousTransformationMatrices
import Catalogue.Properties.TwoBlockUpperTriangularMatrixAlgebras

/-! The properties of the algebra `T_{3,1}(R)` of homogeneous transformation matrices that the
record O000326 asserts. The algebra is the two-block upper triangular algebra with diagonal blocks
of sizes `3` and `1`, so each property is the case `a = 3`, `b = 1` of
`Catalogue.Properties.TwoBlockUpperTriangularMatrixAlgebras`.

* `T_{3,1}(R)` is unital and associative over every commutative ring (`isUnital`,
  `isAssociative`).
* Over a nontrivial commutative ring, `T_{3,1}(R)` is not commutative, since
  `E_11 E_14 = E_14` and `E_14 E_11 = 0` (`not_isCommutative`), and not local, since `E_11` is an
  idempotent other than `0` and `1` (`not_isLocal`).
* Over a field, `T_{3,1}(F)` is not semisimple, since `N := E_14` satisfies `NXN = 0` for every
  `X` in the algebra (`not_isSemisimple`). -/

namespace Catalogue

open OpenTanuki Properties

namespace HomogeneousTransformationMatrices

/-- `T_{3,1}(R)` is unital, with the identity matrix as its identity. -/
theorem isUnital (R : Type*) [CommRing R] :
    Properties.IsUnital (HomogeneousTransformationMatrices R) :=
  TwoBlockUpperTriangularMatrixAlgebras.isUnital 3 1 R

/-- `T_{3,1}(R)` is associative. -/
theorem isAssociative (R : Type*) [CommRing R] :
    IsAssociative (HomogeneousTransformationMatrices R) :=
  TwoBlockUpperTriangularMatrixAlgebras.isAssociative 3 1 R

/-- `T_{3,1}(R)` is not commutative over every nontrivial commutative ring: the matrix units
satisfy `E_11 E_14 = E_14` and `E_14 E_11 = 0`. -/
theorem not_isCommutative (R : Type*) [CommRing R] [Nontrivial R] :
    ¬IsCommutative (HomogeneousTransformationMatrices R) :=
  TwoBlockUpperTriangularMatrixAlgebras.not_isCommutative (by norm_num) (by norm_num) R

/-- `T_{3,1}(F)` is not semisimple over every field `F`: the matrix unit `N := E_14` is not zero and
`NXN = 0` for every `X` in the algebra. -/
theorem not_isSemisimple (F : Type*) [Field F] :
    ¬IsSemisimple (HomogeneousTransformationMatrices F) :=
  TwoBlockUpperTriangularMatrixAlgebras.not_isSemisimple (by norm_num) (by norm_num) F

/-- `T_{3,1}(R)` is not local over every nontrivial commutative ring, since the matrix unit `E_11`
is an idempotent other than `0` and `1`. -/
theorem not_isLocal (R : Type*) [CommRing R] [Nontrivial R] :
    ¬IsLocal (HomogeneousTransformationMatrices R) :=
  TwoBlockUpperTriangularMatrixAlgebras.not_isLocal (by norm_num) (by norm_num) R

end HomogeneousTransformationMatrices

end Catalogue
