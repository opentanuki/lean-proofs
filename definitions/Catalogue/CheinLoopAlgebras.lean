import Catalogue.CheinLoops
import Catalogue.Support.Loops

/-! The Chein loop algebras and their maps: O000603 (Chein loop algebras), M002206 (Chein loop
algebra multiplication), M002207 (Chein loop algebra left division), M002208 (Chein loop algebra
right division), M002209 (Chein loop algebra squaring), M002210 (Chein loop algebra commutator), and
M002211 (Chein loop algebra associator).

The loop algebra `R[M(G, 2)]` is the magma algebra of the Chein loop, with the basis ordered by the
numbering `CheinLoops.equiv e` of a numbering `e` of `G`. -/

namespace Catalogue

open OpenTanuki Structures Module

/-- The loop algebra `R[M(G, 2)]` of the Chein loop of a group `G` over a commutative ring `R`: the
free `R`-module with basis `[x]` for `x ∈ M(G, 2)` and the product `[x][y] := [xy]`. -/
abbrev CheinLoopAlgebras (G : Type*) [Group G] (R : Type*) [CommRing R] : Type _ :=
  MagmaAlgebra R (CheinLoops G)

/-- The basis `[(g_0, 0)], …, [(g_{m-1}, 0)], [(g_0, 1)], …, [(g_{m-1}, 1)]` of `R[M(G, 2)]` for a
numbering `e` of `G`, with `g_i := e.symm i`. -/
noncomputable def CheinLoopAlgebras.basis (G : Type*) [Group G] (R : Type*) [CommRing R] {m : ℕ}
    (e : G ≃ Fin m) : Basis (Fin (m + m)) R (CheinLoopAlgebras G R) :=
  MagmaAlgebra.basis R (CheinLoops G) (CheinLoops.equiv e)

/-- The multiplication of `R[M(G, 2)]`, the bilinear map `(x, y) ↦ xy`. -/
noncomputable def cheinLoopAlgebraMultiplication (G : Type*) [Group G] (R : Type*) [CommRing R] :
    CheinLoopAlgebras G R →ₗ[R] CheinLoopAlgebras G R →ₗ[R] CheinLoopAlgebras G R :=
  LinearMap.mul R (CheinLoopAlgebras G R)

/-- The left division of `R[M(G, 2)]`, the bilinear map with `[a] \ [b] := [a \ b]`. -/
noncomputable def cheinLoopAlgebraLeftDivision (G : Type*) [Group G] (R : Type*) [CommRing R] :
    CheinLoopAlgebras G R →ₗ[R] CheinLoopAlgebras G R →ₗ[R] CheinLoopAlgebras G R :=
  quasigroupLeftDivision R (CheinLoops G)

/-- The right division of `R[M(G, 2)]`, the bilinear map with `[a] / [b] := [a / b]`. -/
noncomputable def cheinLoopAlgebraRightDivision (G : Type*) [Group G] (R : Type*) [CommRing R] :
    CheinLoopAlgebras G R →ₗ[R] CheinLoopAlgebras G R →ₗ[R] CheinLoopAlgebras G R :=
  quasigroupRightDivision R (CheinLoops G)

/-- Squaring in `R[M(G, 2)]`, `x ↦ xx`: the coordinates of `xx` in the basis of a numbering `e` of `G`
as polynomials in the coordinates of `x`. -/
noncomputable def cheinLoopAlgebraSquaring (G : Type*) [Group G] (R : Type*) [CommRing R] {m : ℕ}
    (e : G ≃ Fin m) : Fin (m + m) → MvPolynomial (Fin (m + m)) R :=
  MagmaAlgebra.squaring R (CheinLoops.equiv e)

/-- The commutator of `R[M(G, 2)]`, the bilinear map `(x, y) ↦ xy - yx`. -/
noncomputable def cheinLoopAlgebraCommutator (G : Type*) [Group G] (R : Type*) [CommRing R] :
    CheinLoopAlgebras G R →ₗ[R] CheinLoopAlgebras G R →ₗ[R] CheinLoopAlgebras G R :=
  MagmaAlgebra.commutatorMap (M := CheinLoops G) R

/-- The associator of `R[M(G, 2)]`, the trilinear map `(x, y, z) ↦ (xy)z - x(yz)`. -/
noncomputable def cheinLoopAlgebraAssociator (G : Type*) [Group G] (R : Type*) [CommRing R] :
    CheinLoopAlgebras G R →ₗ[R] CheinLoopAlgebras G R →ₗ[R] CheinLoopAlgebras G R →ₗ[R]
      CheinLoopAlgebras G R :=
  MagmaAlgebra.associatorMap (M := CheinLoops G) R

end Catalogue
