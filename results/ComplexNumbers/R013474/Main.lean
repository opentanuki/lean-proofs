import ComplexNumbers.R013472.Main

/-! Over every commutative ring of characteristic `2`, complex squaring agrees with split-complex
squaring, so result R011488 for the latter holds for the former as well. -/

namespace ComplexNumbers.R013474

open OpenTanuki Catalogue MvPolynomial

/-- Let `R` be a commutative ring of characteristic `2`. Then split-complex squaring and complex
squaring give values with the same coordinates at inputs with the same coordinates. -/
theorem main (R : Type*) [CommRing R] [CharP R 2] (z : Fin 2 → R) (k : Fin 2) :
    eval z (splitComplexSquaring R k) =
      eval z (complexSquaring R k) :=
  ComplexNumbers.R013472.coords_E02 R z k

end ComplexNumbers.R013474
