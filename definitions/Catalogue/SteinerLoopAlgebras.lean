import Catalogue.SteinerLoops
import Catalogue.Support.Loops

/-! The algebra `R[L(S)]` and its maps: O000609 (Steiner loop algebras) and the maps M002224 to M002226
(Steiner loop algebra multiplication, squaring, and associator). -/

namespace Catalogue

open OpenTanuki Structures Module

/-- The loop algebra `R[L(S)]` of the Steiner loop of a Steiner triple system with table `t`, over a
commutative ring `R`: the free `R`-module with basis `[e], [1], …, [v]` and the product `[x][y] :=
[xy]`. -/
abbrev SteinerLoopAlgebras {v : ℕ} (t : SteinerTable v) (R : Type*) [CommRing R] : Type _ :=
  MagmaAlgebra R (SteinerLoops t)

/-- The basis `[e], [1], …, [v]` of `R[L(S)]`, in which `[e]` has the index `0` and the point with
label `i` the index `i + 1`. -/
noncomputable def SteinerLoopAlgebras.basis {v : ℕ} (t : SteinerTable v) (R : Type*) [CommRing R] :
    Basis (Fin (v + 1)) R (SteinerLoopAlgebras t R) :=
  MagmaAlgebra.basis R (SteinerLoops t) (SteinerLoops.equiv t)

/-- The multiplication of `R[L(S)]`, the bilinear map `(x, y) ↦ xy`. -/
noncomputable def steinerLoopAlgebraMultiplication {v : ℕ} (t : SteinerTable v) (R : Type*) [CommRing R] :
    SteinerLoopAlgebras t R →ₗ[R] SteinerLoopAlgebras t R →ₗ[R] SteinerLoopAlgebras t R :=
  LinearMap.mul R (SteinerLoopAlgebras t R)

/-- Squaring in `R[L(S)]`, `x ↦ xx`: the coordinates of `xx` in the basis numbered by
`SteinerLoops.equiv t` as polynomials in the coordinates of `x`. -/
noncomputable def steinerLoopAlgebraSquaring {v : ℕ} (t : SteinerTable v) (R : Type*) [CommRing R] :
    Fin (v + 1) → MvPolynomial (Fin (v + 1)) R :=
  MagmaAlgebra.squaring R (SteinerLoops.equiv t)

/-- The associator of `R[L(S)]`, the trilinear map `(x, y, z) ↦ (xy)z - x(yz)`. -/
noncomputable def steinerLoopAlgebraAssociator {v : ℕ} (t : SteinerTable v) (R : Type*) [CommRing R] :
    SteinerLoopAlgebras t R →ₗ[R] SteinerLoopAlgebras t R →ₗ[R] SteinerLoopAlgebras t R
      →ₗ[R] SteinerLoopAlgebras t R :=
  MagmaAlgebra.associatorMap (M := SteinerLoops t) R

end Catalogue
