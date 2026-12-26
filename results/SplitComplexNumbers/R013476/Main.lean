import ComplexNumbers.R013475.Main

/-! Over every commutative ring of characteristic `2`, the split-complex norm agrees with the
complex norm, so result R010846 for the latter holds for the former as well. -/

namespace SplitComplexNumbers.R013476

open OpenTanuki Catalogue MvPolynomial

/-- Let `R` be a commutative ring of characteristic `2`. Then the split-complex norm and the complex
norm give values with the same coordinates at inputs with the same coordinates. -/
theorem main (R : Type*) [CommRing R] [CharP R 2] (z : Fin 2 → R) (k : Fin 1) :
    eval z (splitComplexNorm R k) =
      eval z (complexNorm R k) :=
  ComplexNumbers.R013475.coords_E03 R z k

end SplitComplexNumbers.R013476
