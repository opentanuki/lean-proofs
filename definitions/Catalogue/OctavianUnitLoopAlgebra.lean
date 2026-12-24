import Catalogue.OctavianUnitLoop
import Catalogue.Support.Loops

/-! The algebra `R[O_240]` and its maps: O000613 (Algebra of the loop of unit octavians) and the maps
M002231 to M002236 (Unit octavian loop algebra multiplication, left division, right division,
squaring, commutator, and associator). -/

namespace Catalogue

open OpenTanuki Structures Module

/-- The loop algebra `R[O_240]` of the loop of the 240 unit octavians, over a commutative ring `R`: the
free `R`-module with basis `[u]` for the unit octavians `u` and the product `[u][v] := [uv]`. -/
abbrev OctavianUnitLoopAlgebra (R : Type*) [CommRing R] : Type _ :=
  MagmaAlgebra R (OctavianUnitLoop)

/-- The basis `[u_0], …, [u_239]` of `R[O_240]` in the numbering of the unit octavians of the record.
-/
noncomputable def OctavianUnitLoopAlgebra.basis (R : Type*) [CommRing R] :
    Basis (Fin (240)) R (OctavianUnitLoopAlgebra R) :=
  MagmaAlgebra.basis R (OctavianUnitLoop) (OctavianUnitLoop.equiv)

/-- The multiplication of `R[O_240]`, the bilinear map `(x, y) ↦ xy`. -/
noncomputable def unitOctavianLoopAlgebraMultiplication (R : Type*) [CommRing R] :
    OctavianUnitLoopAlgebra R →ₗ[R] OctavianUnitLoopAlgebra R →ₗ[R] OctavianUnitLoopAlgebra R :=
  LinearMap.mul R (OctavianUnitLoopAlgebra R)

/-- The left division of `R[O_240]`, the bilinear map with `[a] \ [b] := [a \ b]`, where `a \ b` is the
unique `c` with `a c = b`. -/
noncomputable def unitOctavianLoopAlgebraLeftDivision (R : Type*) [CommRing R] :
    OctavianUnitLoopAlgebra R →ₗ[R] OctavianUnitLoopAlgebra R →ₗ[R] OctavianUnitLoopAlgebra R :=
  quasigroupLeftDivision R (OctavianUnitLoop)

/-- The right division of `R[O_240]`, the bilinear map with `[a] / [b] := [a / b]`, where `a / b` is
the unique `c` with `c b = a`. -/
noncomputable def unitOctavianLoopAlgebraRightDivision (R : Type*) [CommRing R] :
    OctavianUnitLoopAlgebra R →ₗ[R] OctavianUnitLoopAlgebra R →ₗ[R] OctavianUnitLoopAlgebra R :=
  quasigroupRightDivision R (OctavianUnitLoop)

/-- Squaring in `R[O_240]`, `x ↦ xx`: the coordinates of `xx` in the basis numbered by
`OctavianUnitLoop.equiv` as polynomials in the coordinates of `x`. -/
noncomputable def unitOctavianLoopAlgebraSquaring (R : Type*) [CommRing R] :
    Fin (240) → MvPolynomial (Fin (240)) R :=
  MagmaAlgebra.squaring R (OctavianUnitLoop.equiv)

/-- The commutator of `R[O_240]`, the bilinear map `(x, y) ↦ xy - yx`. -/
noncomputable def unitOctavianLoopAlgebraCommutator (R : Type*) [CommRing R] :
    OctavianUnitLoopAlgebra R →ₗ[R] OctavianUnitLoopAlgebra R →ₗ[R] OctavianUnitLoopAlgebra R :=
  MagmaAlgebra.commutatorMap (M := OctavianUnitLoop) R

/-- The associator of `R[O_240]`, the trilinear map `(x, y, z) ↦ (xy)z - x(yz)`. -/
noncomputable def unitOctavianLoopAlgebraAssociator (R : Type*) [CommRing R] :
    OctavianUnitLoopAlgebra R →ₗ[R] OctavianUnitLoopAlgebra R →ₗ[R] OctavianUnitLoopAlgebra R
      →ₗ[R] OctavianUnitLoopAlgebra R :=
  MagmaAlgebra.associatorMap (M := OctavianUnitLoop) R

end Catalogue
