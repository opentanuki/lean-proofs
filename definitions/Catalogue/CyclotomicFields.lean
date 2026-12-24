import OpenTanuki.FieldTheory.CyclotomicModel

/-! The cyclotomic fields and their Galois automorphisms: O000960 (Cyclotomic fields), M003105
(Cyclotomic Galois automorphism), and M003106 (Cyclotomic complex conjugation).

The field `ℚ(ζ_n)` is the framework's exact model `CycModel n`, the quotient `ℚ[x]/(Φ_n)` on the
coordinates in the power basis `1, ζ_n, …, ζ_n^(φ(n) - 1)`. Its multiplication, squaring, inverse,
norm, and trace are those of `Catalogue.UnivariatePolynomialQuotients` for `Φ_n` over `ℚ`. -/

namespace Catalogue

open OpenTanuki Module

/-- The cyclotomic field `ℚ(ζ_n) := ℚ[x]/(Φ_n)`, on the coordinates in the power basis. -/
abbrev CyclotomicFields (n : ℕ) : Type :=
  OpenTanuki.FieldTheory.CycModel n

/-- The power basis `1, ζ_n, …, ζ_n^(φ(n) - 1)` of `ℚ(ζ_n)`. -/
noncomputable def CyclotomicFields.basis (n : ℕ) : Basis (Fin n.totient) ℚ (CyclotomicFields n) :=
  StructAlg.basis

/-- The cyclotomic Galois automorphism `σ_a`, the `ℚ`-linear map that sends each basis element
`ζ_n^i` to `ζ_n^(a i)`; for `a` prime to `n` it is the automorphism of `ℚ(ζ_n)` with
`σ_a(ζ_n) = ζ_n^a`. -/
noncomputable def cyclotomicGaloisAutomorphism (n : ℕ) [NeZero n] (a : ℤ) :
    CyclotomicFields n →ₗ[ℚ] CyclotomicFields n :=
  (CyclotomicFields.basis n).constr ℚ fun i =>
    OpenTanuki.FieldTheory.CycModel.root n ^ (a * (i : ℤ))

/-- Cyclotomic complex conjugation, the automorphism of `ℚ(ζ_n)` that sends `ζ_n` to
`ζ_n^(-1) = ζ_n^(n-1)`, as a linear map over `ℚ`. -/
noncomputable def cyclotomicComplexConjugation (n : ℕ) [NeZero n] :
    CyclotomicFields n →ₗ[ℚ] CyclotomicFields n :=
  (OpenTanuki.FieldTheory.CycModel.conjugation n).toLinearMap

end Catalogue
