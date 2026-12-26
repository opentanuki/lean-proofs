import HyperDualNumbers.R013483.Main

/-! Over every commutative ring of characteristic `2`, hyper-dual squaring agrees with degenerate
Clifford squaring for `p = q = 0` and `r = 2`, so result R011226 for the latter holds for the former
as well. -/

namespace HyperDualNumbers.R013484

open OpenTanuki Catalogue MvPolynomial

/-- Let `R` be a commutative ring of characteristic `2`. Then hyper-dual squaring and degenerate
Clifford squaring for `p = q = 0` and `r = 2` give values with the same coordinates at inputs with
the same coordinates. -/
theorem main (R : Type*) [CommRing R] [CharP R 2] (a : Fin 4 → R) (k : Fin 4) :
    eval a (hyperDualSquaring R k) =
      eval a (degenerateCliffordSquaring 0 0 2 R k) :=
  HyperDualNumbers.R013483.coords_E07 R a k

end HyperDualNumbers.R013484
