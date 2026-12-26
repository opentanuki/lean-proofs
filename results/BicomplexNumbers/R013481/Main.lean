import BicomplexNumbers.R013479.Main

/-! Over every commutative ring of characteristic `2`, bicomplex squaring agrees with quaternion
squaring, so result R011190 for the latter holds for the former as well. -/

namespace BicomplexNumbers.R013481

open OpenTanuki Catalogue MvPolynomial

/-- Let `R` be a commutative ring of characteristic `2`. Then bicomplex squaring and quaternion
squaring give values with the same coordinates at inputs with the same coordinates. -/
theorem main (R : Type*) [CommRing R] [CharP R 2] (x : Fin 4 → R) (k : Fin 4) :
    eval x (bicomplexSquaring R k) =
      eval x (quaternionSquaring R k) :=
  BicomplexNumbers.R013479.coords_E05 R x k

end BicomplexNumbers.R013481
