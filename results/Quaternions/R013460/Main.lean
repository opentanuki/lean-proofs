import CayleyDicksonAlgebras.R013457.Main

/-! Quaternion squaring agrees with Cayley-Dickson squaring for `n = 2`, so result R011098 for the
latter holds for the former as well. -/

namespace Quaternions.R013460

open OpenTanuki Catalogue MvPolynomial

/-- Let `R` be a commutative ring. Then quaternion squaring and Cayley-Dickson squaring for `n = 2`
give values with the same coordinates at inputs with the same coordinates. -/
theorem main (R : Type*) [CommRing R] (q : Fin 4 → R) (k : Fin 4) :
    eval q (quaternionSquaring R k) =
      eval q (cayleyDicksonSquaring 2 R k) :=
  CayleyDicksonAlgebras.R013457.coords_D02 R q k

end Quaternions.R013460
