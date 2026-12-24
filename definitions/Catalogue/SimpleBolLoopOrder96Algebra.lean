import Catalogue.SimpleBolLoopOrder96
import Catalogue.Support.Loops

/-! The algebra `R[B_96]` and its maps: O000615 (Algebra of the simple Bol loop of order 96) and the
maps M002237 to M002242 (Simple Bol loop algebra multiplication, left division, right division,
squaring, commutator, and associator). -/

namespace Catalogue

open OpenTanuki Structures Module

/-- The loop algebra `R[B_96]` of the simple Bol loop of order 96, over a commutative ring `R`: the
free `R`-module with basis `[π]` for the 96 elements `π` of the loop and the product `[π][σ] := [π
∘ σ]`. -/
abbrev SimpleBolLoopOrder96Algebra (R : Type*) [CommRing R] : Type _ :=
  MagmaAlgebra R (SimpleBolLoopOrder96)

/-- The basis of `R[B_96]` in the numbering of the elements of the loop of the record. -/
noncomputable def SimpleBolLoopOrder96Algebra.basis (R : Type*) [CommRing R] :
    Basis (Fin (96)) R (SimpleBolLoopOrder96Algebra R) :=
  MagmaAlgebra.basis R (SimpleBolLoopOrder96) (SimpleBolLoopOrder96.equiv)

/-- The multiplication of `R[B_96]`, the bilinear map `(x, y) ↦ xy`. -/
noncomputable def simpleBolLoopAlgebraMultiplication (R : Type*) [CommRing R] :
    SimpleBolLoopOrder96Algebra R →ₗ[R] SimpleBolLoopOrder96Algebra R
      →ₗ[R] SimpleBolLoopOrder96Algebra R :=
  LinearMap.mul R (SimpleBolLoopOrder96Algebra R)

/-- The left division of `R[B_96]`, the bilinear map with `[a] \ [b] := [a \ b]`, where `a \ b` is the
unique `c` with `a c = b`. -/
noncomputable def simpleBolLoopAlgebraLeftDivision (R : Type*) [CommRing R] :
    SimpleBolLoopOrder96Algebra R →ₗ[R] SimpleBolLoopOrder96Algebra R
      →ₗ[R] SimpleBolLoopOrder96Algebra R :=
  quasigroupLeftDivision R (SimpleBolLoopOrder96)

/-- The right division of `R[B_96]`, the bilinear map with `[a] / [b] := [a / b]`, where `a / b` is the
unique `c` with `c b = a`. -/
noncomputable def simpleBolLoopAlgebraRightDivision (R : Type*) [CommRing R] :
    SimpleBolLoopOrder96Algebra R →ₗ[R] SimpleBolLoopOrder96Algebra R
      →ₗ[R] SimpleBolLoopOrder96Algebra R :=
  quasigroupRightDivision R (SimpleBolLoopOrder96)

/-- Squaring in `R[B_96]`, `x ↦ xx`: the coordinates of `xx` in the basis numbered by
`SimpleBolLoopOrder96.equiv` as polynomials in the coordinates of `x`. -/
noncomputable def simpleBolLoopAlgebraSquaring (R : Type*) [CommRing R] :
    Fin (96) → MvPolynomial (Fin (96)) R :=
  MagmaAlgebra.squaring R (SimpleBolLoopOrder96.equiv)

/-- The commutator of `R[B_96]`, the bilinear map `(x, y) ↦ xy - yx`. -/
noncomputable def simpleBolLoopAlgebraCommutator (R : Type*) [CommRing R] :
    SimpleBolLoopOrder96Algebra R →ₗ[R] SimpleBolLoopOrder96Algebra R
      →ₗ[R] SimpleBolLoopOrder96Algebra R :=
  MagmaAlgebra.commutatorMap (M := SimpleBolLoopOrder96) R

/-- The associator of `R[B_96]`, the trilinear map `(x, y, z) ↦ (xy)z - x(yz)`. -/
noncomputable def simpleBolLoopAlgebraAssociator (R : Type*) [CommRing R] :
    SimpleBolLoopOrder96Algebra R →ₗ[R] SimpleBolLoopOrder96Algebra R →ₗ[R] SimpleBolLoopOrder96Algebra R
      →ₗ[R] SimpleBolLoopOrder96Algebra R :=
  MagmaAlgebra.associatorMap (M := SimpleBolLoopOrder96) R

end Catalogue
