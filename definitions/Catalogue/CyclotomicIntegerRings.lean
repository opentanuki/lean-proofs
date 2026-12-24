import Catalogue.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-! The rings of cyclotomic integers: O000961 (Rings of cyclotomic integers).

The ring `ℤ[ζ_n]` is Mathlib's `AdjoinRoot (cyclotomic n ℤ)`, the quotient `ℤ[x]/(Φ_n)`, with the
power basis `1, ζ_n, …, ζ_n^(φ(n) - 1)`. Its multiplication, squaring, norm, and trace are those of
`Catalogue.UnivariatePolynomialQuotients` for `Φ_n` over `ℤ`. -/

namespace Catalogue

open Module

/-- The ring of cyclotomic integers `ℤ[ζ_n] := ℤ[x]/(Φ_n)`. -/
abbrev CyclotomicIntegerRings (n : ℕ) : Type :=
  AdjoinRoot (Polynomial.cyclotomic n ℤ)

/-- The power basis `1, ζ_n, …, ζ_n^(φ(n) - 1)` of `ℤ[ζ_n]`. -/
noncomputable def CyclotomicIntegerRings.basis (n : ℕ) :
    Basis (Fin n.totient) ℤ (CyclotomicIntegerRings n) :=
  monicQuotientBasis (Polynomial.cyclotomic n ℤ) n.totient
    (Polynomial.degree_cyclotomic n ℤ).le
    (by rw [← Polynomial.natDegree_cyclotomic n ℤ]; exact (Polynomial.cyclotomic.monic n ℤ).coeff_natDegree)

end Catalogue
