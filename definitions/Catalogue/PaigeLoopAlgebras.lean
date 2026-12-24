import Catalogue.PaigeLoops
import Catalogue.Support.Loops

/-! The algebra `R[M*(q)]` and its maps: O000601 (Paige loop algebras) and the maps M002200 to M002205
(Paige loop algebra multiplication, left division, right division, squaring, commutator, and
associator). -/

namespace Catalogue

open OpenTanuki Structures Module

/-- The loop algebra `R[M*(q)]` of the Paige loop over a field `F` with `q` elements, over a
commutative ring `R`: the free `R`-module with basis `[x]` for `x ∈ M*(q)` and the product `[x][y]
:= [xy]`. -/
abbrev PaigeLoopAlgebras (F : Type*) [Field F] (R : Type*) [CommRing R] : Type _ :=
  MagmaAlgebra R (PaigeLoops F)

/-- The basis `[x_0], …, [x_{N-1}]` of `R[M*(q)]` for a numbering `e` of `M*(q)`, with `x_i := e.symm
i`. -/
noncomputable def PaigeLoopAlgebras.basis (F : Type*) [Field F] (R : Type*) [CommRing R] {N : ℕ} (e : PaigeLoops F ≃ Fin N) :
    Basis (Fin (N)) R (PaigeLoopAlgebras F R) :=
  MagmaAlgebra.basis R (PaigeLoops F) (e)

/-- The multiplication of `R[M*(q)]`, the bilinear map `(x, y) ↦ xy`. -/
noncomputable def paigeLoopAlgebraMultiplication (F : Type*) [Field F] (R : Type*) [CommRing R] :
    PaigeLoopAlgebras F R →ₗ[R] PaigeLoopAlgebras F R →ₗ[R] PaigeLoopAlgebras F R :=
  LinearMap.mul R (PaigeLoopAlgebras F R)

/-- The left division of `R[M*(q)]`, the bilinear map with `[a] \ [b] := [a \ b]`, where `a \ b` is the
unique `c` with `a c = b`. -/
noncomputable def paigeLoopAlgebraLeftDivision (F : Type*) [Field F] (R : Type*) [CommRing R] :
    PaigeLoopAlgebras F R →ₗ[R] PaigeLoopAlgebras F R →ₗ[R] PaigeLoopAlgebras F R :=
  quasigroupLeftDivision R (PaigeLoops F)

/-- The right division of `R[M*(q)]`, the bilinear map with `[a] / [b] := [a / b]`, where `a / b` is
the unique `c` with `c b = a`. -/
noncomputable def paigeLoopAlgebraRightDivision (F : Type*) [Field F] (R : Type*) [CommRing R] :
    PaigeLoopAlgebras F R →ₗ[R] PaigeLoopAlgebras F R →ₗ[R] PaigeLoopAlgebras F R :=
  quasigroupRightDivision R (PaigeLoops F)

/-- Squaring in `R[M*(q)]`, `x ↦ xx`: the coordinates of `xx` in the basis numbered by `e` as
polynomials in the coordinates of `x`. -/
noncomputable def paigeLoopAlgebraSquaring (F : Type*) [Field F] (R : Type*) [CommRing R] {N : ℕ} (e : PaigeLoops F ≃ Fin N) :
    Fin (N) → MvPolynomial (Fin (N)) R :=
  MagmaAlgebra.squaring R (e)

/-- The commutator of `R[M*(q)]`, the bilinear map `(x, y) ↦ xy - yx`. -/
noncomputable def paigeLoopAlgebraCommutator (F : Type*) [Field F] (R : Type*) [CommRing R] :
    PaigeLoopAlgebras F R →ₗ[R] PaigeLoopAlgebras F R →ₗ[R] PaigeLoopAlgebras F R :=
  MagmaAlgebra.commutatorMap (M := PaigeLoops F) R

/-- The associator of `R[M*(q)]`, the trilinear map `(x, y, z) ↦ (xy)z - x(yz)`. -/
noncomputable def paigeLoopAlgebraAssociator (F : Type*) [Field F] (R : Type*) [CommRing R] :
    PaigeLoopAlgebras F R →ₗ[R] PaigeLoopAlgebras F R →ₗ[R] PaigeLoopAlgebras F R
      →ₗ[R] PaigeLoopAlgebras F R :=
  MagmaAlgebra.associatorMap (M := PaigeLoops F) R

end Catalogue
