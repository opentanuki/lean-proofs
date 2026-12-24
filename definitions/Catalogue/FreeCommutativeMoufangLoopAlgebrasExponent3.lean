import Catalogue.FreeCommutativeMoufangLoopsExponent3
import Catalogue.Support.Loops

/-! The algebra `R[F_n]` and its maps: O000611 (Free commutative Moufang loop algebras of exponent
three) and the maps M002227 to M002230 (Free commutative Moufang loop algebra multiplication, left
division, squaring, and associator). -/

namespace Catalogue

open OpenTanuki Structures Module

/-- The loop algebra `R[F_n]` of the free commutative Moufang loop of exponent three on `n` generators,
over a commutative ring `R`: the free `R`-module with basis `[x]` for `x ∈ F_n` and the product
`[x][y] := [xy]`. -/
abbrev FreeCommutativeMoufangLoopAlgebrasExponent3 (n : ℕ) (R : Type*) [CommRing R] : Type _ :=
  MagmaAlgebra R (FreeCommutativeMoufangLoopsExponent3 n)

/-- The basis `[x_0], …, [x_{N-1}]` of `R[F_n]` for a numbering `e` of `F_n`, with `x_i := e.symm i`.
-/
noncomputable def FreeCommutativeMoufangLoopAlgebrasExponent3.basis (n : ℕ) (R : Type*) [CommRing R] {N : ℕ} (e : FreeCommutativeMoufangLoopsExponent3 n ≃ Fin N) :
    Basis (Fin (N)) R (FreeCommutativeMoufangLoopAlgebrasExponent3 n R) :=
  MagmaAlgebra.basis R (FreeCommutativeMoufangLoopsExponent3 n) (e)

/-- The multiplication of `R[F_n]`, the bilinear map `(x, y) ↦ xy`. -/
noncomputable def freeCommutativeMoufangLoopAlgebraMultiplication (n : ℕ) (R : Type*) [CommRing R] :
    FreeCommutativeMoufangLoopAlgebrasExponent3 n R →ₗ[R] FreeCommutativeMoufangLoopAlgebrasExponent3 n R
      →ₗ[R] FreeCommutativeMoufangLoopAlgebrasExponent3 n R :=
  LinearMap.mul R (FreeCommutativeMoufangLoopAlgebrasExponent3 n R)

/-- The left division of `R[F_n]`, the bilinear map with `[a] \ [b] := [a \ b]`, where `a \ b` is the
unique `c` with `a c = b`. -/
noncomputable def freeCommutativeMoufangLoopAlgebraLeftDivision (n : ℕ) (R : Type*) [CommRing R] :
    FreeCommutativeMoufangLoopAlgebrasExponent3 n R →ₗ[R] FreeCommutativeMoufangLoopAlgebrasExponent3 n R
      →ₗ[R] FreeCommutativeMoufangLoopAlgebrasExponent3 n R :=
  quasigroupLeftDivision R (FreeCommutativeMoufangLoopsExponent3 n)

/-- Squaring in `R[F_n]`, `x ↦ xx`: the coordinates of `xx` in the basis numbered by `e` as polynomials
in the coordinates of `x`. -/
noncomputable def freeCommutativeMoufangLoopAlgebraSquaring (n : ℕ) (R : Type*) [CommRing R] {N : ℕ} (e : FreeCommutativeMoufangLoopsExponent3 n ≃ Fin N) :
    Fin (N) → MvPolynomial (Fin (N)) R :=
  MagmaAlgebra.squaring R (e)

/-- The associator of `R[F_n]`, the trilinear map `(x, y, z) ↦ (xy)z - x(yz)`. -/
noncomputable def freeCommutativeMoufangLoopAlgebraAssociator (n : ℕ) (R : Type*) [CommRing R] :
    FreeCommutativeMoufangLoopAlgebrasExponent3 n R →ₗ[R] FreeCommutativeMoufangLoopAlgebrasExponent3 n R →ₗ[R] FreeCommutativeMoufangLoopAlgebrasExponent3 n R
      →ₗ[R] FreeCommutativeMoufangLoopAlgebrasExponent3 n R :=
  MagmaAlgebra.associatorMap (M := FreeCommutativeMoufangLoopsExponent3 n) R

end Catalogue
