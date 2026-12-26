import CayleyDicksonAlgebras.R013445.Main

/-! Cayley-Dickson multiplication for `n = 2` agrees with quaternion multiplication, so result
R000059 for the latter holds for the former as well. -/

namespace CayleyDicksonAlgebras.R013451

open OpenTanuki Catalogue MvPolynomial

/-- Let `R` be a commutative ring. Then quaternion multiplication and Cayley-Dickson multiplication
for `n = 2` give values with the same coordinates at inputs with the same coordinates. -/
theorem main (R : Type*) [CommRing R] (x y : Fin 4 → R) (k : Fin 4) :
    (Quaternions.basis R).repr (quaternionMultiplication R (∑ i, x i • Quaternions.basis R i) (∑ i, y i • Quaternions.basis R i)) k =
      (CayleyDicksonAlgebras.basis 2 R).repr (cayleyDicksonMultiplication 2 R (∑ i, x i • CayleyDicksonAlgebras.basis 2 R i) (∑ i, y i • CayleyDicksonAlgebras.basis 2 R i)) k :=
  CayleyDicksonAlgebras.R013445.coords_D01 R x y k

end CayleyDicksonAlgebras.R013451
