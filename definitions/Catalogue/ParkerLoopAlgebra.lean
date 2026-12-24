import Catalogue.ParkerLoop
import Catalogue.Support.Loops

/-! The algebra `R[P]` and its maps: O000607 (Parker loop algebra) and the maps M002218 to M002223
(Parker loop algebra multiplication, left division, right division, squaring, commutator, and
associator). -/

namespace Catalogue

open OpenTanuki Structures Module

/-- The loop algebra `R[P]` of the Parker loop, over a commutative ring `R`: the free `R`-module with
basis `[u]` for the 8192 elements `u` of the Parker loop and the product `[u][v] := [uv]`. -/
abbrev ParkerLoopAlgebra (R : Type*) [CommRing R] : Type _ :=
  MagmaAlgebra R (ParkerLoop)

/-- The basis of `R[P]` in the numbering of the Parker loop, in which `[(s, x)]` with `x = Σ_i x_i b_i`
has the index `4096 s + Σ_i x_i 2^i`. -/
noncomputable def ParkerLoopAlgebra.basis (R : Type*) [CommRing R] :
    Basis (Fin (2 ^ (12 + 1))) R (ParkerLoopAlgebra R) :=
  MagmaAlgebra.basis R (ParkerLoop) (ParkerLoop.equiv)

/-- The multiplication of `R[P]`, the bilinear map `(x, y) ↦ xy`. -/
noncomputable def parkerLoopAlgebraMultiplication (R : Type*) [CommRing R] :
    ParkerLoopAlgebra R →ₗ[R] ParkerLoopAlgebra R →ₗ[R] ParkerLoopAlgebra R :=
  LinearMap.mul R (ParkerLoopAlgebra R)

/-- The left division of `R[P]`, the bilinear map with `[a] \ [b] := [a \ b]`, where `a \ b` is the
unique `c` with `a c = b`. -/
noncomputable def parkerLoopAlgebraLeftDivision (R : Type*) [CommRing R] :
    ParkerLoopAlgebra R →ₗ[R] ParkerLoopAlgebra R →ₗ[R] ParkerLoopAlgebra R :=
  quasigroupLeftDivision R (ParkerLoop)

/-- The right division of `R[P]`, the bilinear map with `[a] / [b] := [a / b]`, where `a / b` is the
unique `c` with `c b = a`. -/
noncomputable def parkerLoopAlgebraRightDivision (R : Type*) [CommRing R] :
    ParkerLoopAlgebra R →ₗ[R] ParkerLoopAlgebra R →ₗ[R] ParkerLoopAlgebra R :=
  quasigroupRightDivision R (ParkerLoop)

/-- Squaring in `R[P]`, `x ↦ xx`: the coordinates of `xx` in the basis numbered by `ParkerLoop.equiv`
as polynomials in the coordinates of `x`. -/
noncomputable def parkerLoopAlgebraSquaring (R : Type*) [CommRing R] :
    Fin (2 ^ (12 + 1)) → MvPolynomial (Fin (2 ^ (12 + 1))) R :=
  MagmaAlgebra.squaring R (ParkerLoop.equiv)

/-- The commutator of `R[P]`, the bilinear map `(x, y) ↦ xy - yx`. -/
noncomputable def parkerLoopAlgebraCommutator (R : Type*) [CommRing R] :
    ParkerLoopAlgebra R →ₗ[R] ParkerLoopAlgebra R →ₗ[R] ParkerLoopAlgebra R :=
  MagmaAlgebra.commutatorMap (M := ParkerLoop) R

/-- The associator of `R[P]`, the trilinear map `(x, y, z) ↦ (xy)z - x(yz)`. -/
noncomputable def parkerLoopAlgebraAssociator (R : Type*) [CommRing R] :
    ParkerLoopAlgebra R →ₗ[R] ParkerLoopAlgebra R →ₗ[R] ParkerLoopAlgebra R
      →ₗ[R] ParkerLoopAlgebra R :=
  MagmaAlgebra.associatorMap (M := ParkerLoop) R

end Catalogue
