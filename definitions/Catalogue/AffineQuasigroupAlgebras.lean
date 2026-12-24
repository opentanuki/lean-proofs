import Catalogue.AffineQuasigroups
import Catalogue.Support.Loops

/-! The algebra `R[Aff(A; a, b, c)]` and its maps: O000621 (Affine quasigroup algebras) and the maps
M002243 to M002248 (Affine quasigroup algebra multiplication, left division, right division,
squaring, commutator, and associator). -/

namespace Catalogue

open OpenTanuki Structures Module

/-- The quasigroup algebra `R[Aff(A; a, b, c)]` of the affine quasigroup `x · y := ax + by + c` on a
commutative ring `A`, over a commutative ring `R`: the free `R`-module with basis `[x]` for `x ∈ A`
and the product `[x][y] := [ax + by + c]`. -/
abbrev AffineQuasigroupAlgebras (A : Type*) [CommRing A] (a b : Aˣ) (c : A) (R : Type*) [CommRing R] : Type _ :=
  MagmaAlgebra R (AffineQuasigroups A a b c)

/-- The basis `[t_0], …, [t_{N-1}]` of `R[Aff(A; a, b, c)]` for a numbering `e` of `A`, with `t_i :=
e.symm i`. -/
noncomputable def AffineQuasigroupAlgebras.basis (A : Type*) [CommRing A] (a b : Aˣ) (c : A) (R : Type*) [CommRing R] {N : ℕ} (e : A ≃ Fin N) :
    Basis (Fin (N)) R (AffineQuasigroupAlgebras A a b c R) :=
  MagmaAlgebra.basis R (AffineQuasigroups A a b c) (AffineQuasigroups.equiv a b c e)

/-- The multiplication of `R[Aff(A; a, b, c)]`, the bilinear map `(x, y) ↦ xy`. -/
noncomputable def affineQuasigroupAlgebraMultiplication (A : Type*) [CommRing A] (a b : Aˣ) (c : A) (R : Type*) [CommRing R] :
    AffineQuasigroupAlgebras A a b c R →ₗ[R] AffineQuasigroupAlgebras A a b c R
      →ₗ[R] AffineQuasigroupAlgebras A a b c R :=
  LinearMap.mul R (AffineQuasigroupAlgebras A a b c R)

/-- The left division of `R[Aff(A; a, b, c)]`, the bilinear map with `[a] \ [b] := [a \ b]`, where `a \
b` is the unique `c` with `a c = b`. -/
noncomputable def affineQuasigroupAlgebraLeftDivision (A : Type*) [CommRing A] (a b : Aˣ) (c : A) (R : Type*) [CommRing R] :
    AffineQuasigroupAlgebras A a b c R →ₗ[R] AffineQuasigroupAlgebras A a b c R
      →ₗ[R] AffineQuasigroupAlgebras A a b c R :=
  quasigroupLeftDivision R (AffineQuasigroups A a b c)

/-- The right division of `R[Aff(A; a, b, c)]`, the bilinear map with `[a] / [b] := [a / b]`, where `a
/ b` is the unique `c` with `c b = a`. -/
noncomputable def affineQuasigroupAlgebraRightDivision (A : Type*) [CommRing A] (a b : Aˣ) (c : A) (R : Type*) [CommRing R] :
    AffineQuasigroupAlgebras A a b c R →ₗ[R] AffineQuasigroupAlgebras A a b c R
      →ₗ[R] AffineQuasigroupAlgebras A a b c R :=
  quasigroupRightDivision R (AffineQuasigroups A a b c)

/-- Squaring in `R[Aff(A; a, b, c)]`, `x ↦ xx`: the coordinates of `xx` in the basis numbered by
`AffineQuasigroups.equiv a b c e` as polynomials in the coordinates of `x`. -/
noncomputable def affineQuasigroupAlgebraSquaring (A : Type*) [CommRing A] (a b : Aˣ) (c : A) (R : Type*) [CommRing R] {N : ℕ} (e : A ≃ Fin N) :
    Fin (N) → MvPolynomial (Fin (N)) R :=
  MagmaAlgebra.squaring R (AffineQuasigroups.equiv a b c e)

/-- The commutator of `R[Aff(A; a, b, c)]`, the bilinear map `(x, y) ↦ xy - yx`. -/
noncomputable def affineQuasigroupAlgebraCommutator (A : Type*) [CommRing A] (a b : Aˣ) (c : A) (R : Type*) [CommRing R] :
    AffineQuasigroupAlgebras A a b c R →ₗ[R] AffineQuasigroupAlgebras A a b c R
      →ₗ[R] AffineQuasigroupAlgebras A a b c R :=
  MagmaAlgebra.commutatorMap (M := AffineQuasigroups A a b c) R

/-- The associator of `R[Aff(A; a, b, c)]`, the trilinear map `(x, y, z) ↦ (xy)z - x(yz)`. -/
noncomputable def affineQuasigroupAlgebraAssociator (A : Type*) [CommRing A] (a b : Aˣ) (c : A) (R : Type*) [CommRing R] :
    AffineQuasigroupAlgebras A a b c R →ₗ[R] AffineQuasigroupAlgebras A a b c R →ₗ[R] AffineQuasigroupAlgebras A a b c R
      →ₗ[R] AffineQuasigroupAlgebras A a b c R :=
  MagmaAlgebra.associatorMap (M := AffineQuasigroups A a b c) R

end Catalogue
