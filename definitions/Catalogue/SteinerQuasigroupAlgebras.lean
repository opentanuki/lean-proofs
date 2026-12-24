import Catalogue.SteinerQuasigroups
import Catalogue.Support.Loops

/-! The algebra `R[Q(S)]` and its maps: O000623 (Steiner quasigroup algebras) and the maps M002249 to
M002251 (Steiner quasigroup algebra multiplication, squaring, and associator). -/

namespace Catalogue

open OpenTanuki Structures Module

/-- The quasigroup algebra `R[Q(S)]` of the Steiner quasigroup of a Steiner triple system with table
`t`, over a commutative ring `R`: the free `R`-module with basis `[1], …, [v]` and the product
`[x][y] := [xy]`. -/
abbrev SteinerQuasigroupAlgebras {v : ℕ} (t : SteinerTable v) (R : Type*) [CommRing R] : Type _ :=
  MagmaAlgebra R (SteinerQuasigroups t)

/-- The basis `[1], …, [v]` of `R[Q(S)]`, in which the point with label `i` has the index `i`. -/
noncomputable def SteinerQuasigroupAlgebras.basis {v : ℕ} (t : SteinerTable v) (R : Type*) [CommRing R] :
    Basis (Fin (v)) R (SteinerQuasigroupAlgebras t R) :=
  MagmaAlgebra.basis R (SteinerQuasigroups t) (SteinerQuasigroups.equiv t)

/-- The multiplication of `R[Q(S)]`, the bilinear map `(x, y) ↦ xy`. -/
noncomputable def steinerQuasigroupAlgebraMultiplication {v : ℕ} (t : SteinerTable v) (R : Type*) [CommRing R] :
    SteinerQuasigroupAlgebras t R →ₗ[R] SteinerQuasigroupAlgebras t R
      →ₗ[R] SteinerQuasigroupAlgebras t R :=
  LinearMap.mul R (SteinerQuasigroupAlgebras t R)

/-- Squaring in `R[Q(S)]`, `x ↦ xx`: the coordinates of `xx` in the basis numbered by
`SteinerQuasigroups.equiv t` as polynomials in the coordinates of `x`. -/
noncomputable def steinerQuasigroupAlgebraSquaring {v : ℕ} (t : SteinerTable v) (R : Type*) [CommRing R] :
    Fin (v) → MvPolynomial (Fin (v)) R :=
  MagmaAlgebra.squaring R (SteinerQuasigroups.equiv t)

/-- The associator of `R[Q(S)]`, the trilinear map `(x, y, z) ↦ (xy)z - x(yz)`. -/
noncomputable def steinerQuasigroupAlgebraAssociator {v : ℕ} (t : SteinerTable v) (R : Type*) [CommRing R] :
    SteinerQuasigroupAlgebras t R →ₗ[R] SteinerQuasigroupAlgebras t R →ₗ[R] SteinerQuasigroupAlgebras t R
      →ₗ[R] SteinerQuasigroupAlgebras t R :=
  MagmaAlgebra.associatorMap (M := SteinerQuasigroups t) R

end Catalogue
