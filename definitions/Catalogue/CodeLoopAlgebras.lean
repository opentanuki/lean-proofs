import Catalogue.CodeLoops
import Catalogue.Support.Loops

/-! The algebra `R[L(C)]` and its maps: O000605 (Code loop algebras) and the maps M002212 to M002217
(Code loop algebra multiplication, left division, right division, squaring, commutator, and
associator). -/

namespace Catalogue

open OpenTanuki Structures Module

/-- The loop algebra `R[L(C)]` of the code loop of a doubly even binary code `C` with the factor set
`f`, over a commutative ring `R`: the free `R`-module with basis `[x]` for `x ∈ L(C)` and the
product `[x][y] := [xy]`. -/
abbrev CodeLoopAlgebras {n : ℕ} {C : Submodule (ZMod 2) (Fin n → ZMod 2)} (h : IsDoublyEven C) (f : CodeFactorSet C) (R : Type*) [CommRing R] : Type _ :=
  MagmaAlgebra R (CodeLoops h f)

/-- The basis `[(0, c_0)], …, [(0, c_{2^k-1})], [(1, c_0)], …, [(1, c_{2^k-1})]` of `R[L(C)]` for a
numbering `e` of the codewords, with `c_i := e.symm i`. -/
noncomputable def CodeLoopAlgebras.basis {n : ℕ} {C : Submodule (ZMod 2) (Fin n → ZMod 2)} (h : IsDoublyEven C) (f : CodeFactorSet C) (R : Type*) [CommRing R] {k : ℕ} (e : C ≃ Fin (2 ^ k)) :
    Basis (Fin (2 ^ (k + 1))) R (CodeLoopAlgebras h f R) :=
  MagmaAlgebra.basis R (CodeLoops h f) (CodeLoops.equiv h f e)

/-- The multiplication of `R[L(C)]`, the bilinear map `(x, y) ↦ xy`. -/
noncomputable def codeLoopAlgebraMultiplication {n : ℕ} {C : Submodule (ZMod 2) (Fin n → ZMod 2)} (h : IsDoublyEven C) (f : CodeFactorSet C) (R : Type*) [CommRing R] :
    CodeLoopAlgebras h f R →ₗ[R] CodeLoopAlgebras h f R →ₗ[R] CodeLoopAlgebras h f R :=
  LinearMap.mul R (CodeLoopAlgebras h f R)

/-- The left division of `R[L(C)]`, the bilinear map with `[a] \ [b] := [a \ b]`, where `a \ b` is the
unique `c` with `a c = b`. -/
noncomputable def codeLoopAlgebraLeftDivision {n : ℕ} {C : Submodule (ZMod 2) (Fin n → ZMod 2)} (h : IsDoublyEven C) (f : CodeFactorSet C) (R : Type*) [CommRing R] :
    CodeLoopAlgebras h f R →ₗ[R] CodeLoopAlgebras h f R →ₗ[R] CodeLoopAlgebras h f R :=
  quasigroupLeftDivision R (CodeLoops h f)

/-- The right division of `R[L(C)]`, the bilinear map with `[a] / [b] := [a / b]`, where `a / b` is the
unique `c` with `c b = a`. -/
noncomputable def codeLoopAlgebraRightDivision {n : ℕ} {C : Submodule (ZMod 2) (Fin n → ZMod 2)} (h : IsDoublyEven C) (f : CodeFactorSet C) (R : Type*) [CommRing R] :
    CodeLoopAlgebras h f R →ₗ[R] CodeLoopAlgebras h f R →ₗ[R] CodeLoopAlgebras h f R :=
  quasigroupRightDivision R (CodeLoops h f)

/-- Squaring in `R[L(C)]`, `x ↦ xx`: the coordinates of `xx` in the basis numbered by `CodeLoops.equiv
h f e` as polynomials in the coordinates of `x`. -/
noncomputable def codeLoopAlgebraSquaring {n : ℕ} {C : Submodule (ZMod 2) (Fin n → ZMod 2)} (h : IsDoublyEven C) (f : CodeFactorSet C) (R : Type*) [CommRing R] {k : ℕ} (e : C ≃ Fin (2 ^ k)) :
    Fin (2 ^ (k + 1)) → MvPolynomial (Fin (2 ^ (k + 1))) R :=
  MagmaAlgebra.squaring R (CodeLoops.equiv h f e)

/-- The commutator of `R[L(C)]`, the bilinear map `(x, y) ↦ xy - yx`. -/
noncomputable def codeLoopAlgebraCommutator {n : ℕ} {C : Submodule (ZMod 2) (Fin n → ZMod 2)} (h : IsDoublyEven C) (f : CodeFactorSet C) (R : Type*) [CommRing R] :
    CodeLoopAlgebras h f R →ₗ[R] CodeLoopAlgebras h f R →ₗ[R] CodeLoopAlgebras h f R :=
  MagmaAlgebra.commutatorMap (M := CodeLoops h f) R

/-- The associator of `R[L(C)]`, the trilinear map `(x, y, z) ↦ (xy)z - x(yz)`. -/
noncomputable def codeLoopAlgebraAssociator {n : ℕ} {C : Submodule (ZMod 2) (Fin n → ZMod 2)} (h : IsDoublyEven C) (f : CodeFactorSet C) (R : Type*) [CommRing R] :
    CodeLoopAlgebras h f R →ₗ[R] CodeLoopAlgebras h f R →ₗ[R] CodeLoopAlgebras h f R
      →ₗ[R] CodeLoopAlgebras h f R :=
  MagmaAlgebra.associatorMap (M := CodeLoops h f) R

end Catalogue
