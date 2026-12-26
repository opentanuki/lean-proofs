import Octonions.R013467.Main

/-! The octonion norm agrees with the group algebra norm for the quaternion group, so result R010263
for the latter holds for the former as well. -/

namespace Octonions.R013468

open OpenTanuki Catalogue MvPolynomial

/-- Let `R` be a commutative ring. Then the group algebra norm for the quaternion group and the
octonion norm give values with the same coordinates at inputs with the same coordinates. -/
theorem main (R : Type*) [CommRing R] (x : Fin 8 → R) (k : Fin 1) :
    eval x (groupAlgebraNormForTheQuaternionGroup R k) =
      eval x (octonionNorm R k) :=
  Octonions.R013467.coords_D04 R x k

end Octonions.R013468
