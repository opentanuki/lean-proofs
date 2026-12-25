import Catalogue.RankHelpers.ResidueFieldTransfer
import Catalogue.UnivariatePolynomialQuotients

/-! Over every nonzero commutative ring `R` and for every monic polynomial `f` of degree
`n`, multiplication modulo `f`, the product of `R[x]/(f)`, has tensor rank at least `n`. The
algebra is unital with the basis `1, x, …, x^(n - 1)`; over a field the products with the identity
give every element, and over a nonzero commutative ring the same bound follows by reducing the
coefficients to the residue field of a maximal ideal. -/

namespace UnivariatePolynomialQuotients.R009067

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every nonzero commutative ring `R` and for every polynomial `f` over `R` that is
monic of degree `n`, given by `f.degree ≤ n` and `f.coeff n = 1`, multiplication in `R[x]/(f)` has
tensor rank at least `n`. -/
theorem main (n : ℕ) (R : Type*) [CommRing R] [Nontrivial R] (f : Polynomial R) (hdeg : f.degree ≤ n)
    (hcoeff : f.coeff n = 1) :
    haveI := Module.Free.of_basis (UnivariatePolynomialQuotients.basis n R f hdeg hcoeff)
    haveI := Module.Finite.of_basis (UnivariatePolynomialQuotients.basis n R f hdeg hcoeff)
    n ≤ bilinearRank (univariatePolynomialQuotientMultiplication R f) := by
  have := Module.Free.of_basis (UnivariatePolynomialQuotients.basis n R f hdeg hcoeff)
  have := Module.Finite.of_basis (UnivariatePolynomialQuotients.basis n R f hdeg hcoeff)
  exact le_algebraRank_of_left_unit (UnivariatePolynomialQuotients.basis n R f hdeg hcoeff) 1 one_mul

end UnivariatePolynomialQuotients.R009067
