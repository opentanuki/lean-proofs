import OpenTanuki.Algebra.NaiveBounds
import OpenTanuki.Algebra.LocalRank
import Catalogue.Properties.MultivariateTruncatedPolynomialAlgebras

/-! Over every field `F`, multiplication in the bivariate truncated polynomial algebra
`F[x, y]/(x^a, y^b)` with `a, b ≥ 1` has tensor rank at least `2 a b - 1`. The algebra has the
monomial basis `x^i y^j` with `i < a` and `j < b`, so its dimension is `a b`, and the monomials
other than `1` span its only maximal ideal. A local algebra of dimension `n` has multiplication
rank at least `2 n - 1` by the Alder–Strassen bound. -/

namespace MultivariateTruncatedPolynomialAlgebras.R009010

open OpenTanuki Catalogue Module

/-- Over every field `F` and for `a, b ≥ 1`, multiplication in `F[x, y]/(x^a, y^b)`, a
local algebra of dimension `a b`, has tensor rank at least `2 a b - 1`. -/
theorem main (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (F : Type*) [Field F] :
    2 * a * b - 1 ≤ bilinearRank (bivariateTruncatedPolynomialMultiplication a b F) := by
  let := Algebra.ofModule (R := F) (A := MultivariateTruncatedPolynomialAlgebras 2 ![a, b] F)
    smul_mul_assoc mul_smul_comm
  have : IsLocalRing (MultivariateTruncatedPolynomialAlgebras 2 ![a, b] F) :=
    MultivariateTruncatedPolynomialAlgebras.isLocal 2 (fun t => by fin_cases t <;> simp [ha, hb]) F
  have h := algebraRank_alderStrassen_local F (MultivariateTruncatedPolynomialAlgebras 2 ![a, b] F)
  have hdim : finrank F (MultivariateTruncatedPolynomialAlgebras 2 ![a, b] F) = a * b := by
    rw [finrank_eq_of_basis (MultivariateTruncatedPolynomialAlgebras.basis 2 ![a, b] F)]
    simp [Fin.prod_univ_two]
  rw [hdim, ← mul_assoc] at h
  exact h

end MultivariateTruncatedPolynomialAlgebras.R009010
