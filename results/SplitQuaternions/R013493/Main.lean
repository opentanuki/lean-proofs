import Quaternions.R013492.Main

/-! Over every commutative ring of characteristic `2`, the split-quaternion norm agrees with the
quaternion squared norm, so result R011243 for the latter holds for the former as well. -/

namespace SplitQuaternions.R013493

open OpenTanuki Catalogue MvPolynomial

/-- Let `R` be a commutative ring of characteristic `2`. Then the split-quaternion norm and the
quaternion squared norm give values with the same coordinates at inputs with the same coordinates.
-/
theorem main (R : Type*) [CommRing R] [CharP R 2] (q : Fin 4 → R) (k : Fin 1) :
    eval q (splitQuaternionNorm R k) =
      eval q (quaternionNorm R k) :=
  Quaternions.R013492.coords_E15 R q k

end SplitQuaternions.R013493
