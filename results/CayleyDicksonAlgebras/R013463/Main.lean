import CayleyDicksonAlgebras.R013462.Main

/-! The Cayley-Dickson norm for `n = 2` agrees with the quaternion squared norm, so result R000014
for the latter holds for the former as well. -/

namespace CayleyDicksonAlgebras.R013463

open OpenTanuki Catalogue MvPolynomial

/-- Let `R` be a commutative ring. Then the quaternion squared norm and the Cayley-Dickson norm for
`n = 2` give values with the same coordinates at inputs with the same coordinates. -/
theorem main (R : Type*) [CommRing R] (x : Fin 4 → R) (k : Fin 1) :
    eval x (quaternionNorm R k) =
      eval x (cayleyDicksonNorm 2 R k) :=
  CayleyDicksonAlgebras.R013462.coords_D03 R x k

end CayleyDicksonAlgebras.R013463
