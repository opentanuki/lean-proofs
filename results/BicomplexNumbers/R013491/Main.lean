import BicomplexNumbers.R013490.Main

/-! Over every commutative ring of characteristic `2`, bicomplex conjugation of type 3 agrees with
quaternion conjugation, so result R000010 for the latter holds for the former as well. -/

namespace BicomplexNumbers.R013491

open OpenTanuki Catalogue MvPolynomial

/-- Let `R` be a commutative ring of characteristic `2`. Then bicomplex conjugation of type 3 and
quaternion conjugation give values with the same coordinates at inputs with the same coordinates. -/
theorem main (R : Type*) [CommRing R] [CharP R 2] (x : Fin 4 → R) (k : Fin 4) :
    (BicomplexNumbers.basis R).repr (bicomplexConjugationType3 R (∑ i, x i • BicomplexNumbers.basis R i)) k =
      (Quaternions.basis R).repr (quaternionConjugation R (∑ i, x i • Quaternions.basis R i)) k :=
  BicomplexNumbers.R013490.coords_E11 R x k

end BicomplexNumbers.R013491
