import Catalogue.FiniteDimensionalPolynomialQuotients

/-! Checks of the polynomial quotient definitions against the records O000114, M000314, and
M000667. For the ideal `I := (x^2 - y, y^2)` of `ℚ[x, y]` (`x := x_1`, `y := x_2`), a Gröbner basis
for the graded reverse lexicographic order, computed outside Lean, is `{x^2 - y, y^2}`, the standard
monomials are `1, y, x, xy`, and the normal forms of products are `x · x = y`, `(xy) · x = 0`,
`(1 + x)(1 + xy) = 1 + x + xy`, and `(2 + x + 3y + xy)^2 = 4 + 13y + 4x + 10xy`; each is checked by
showing that the difference lies in `I`. The squaring map gives, in every basis, the coordinates of
the square. -/

namespace Catalogue.Tests.FiniteDimensionalPolynomialQuotients

open Catalogue OpenTanuki MvPolynomial Module

/-- The ideal `(x^2 - y, y^2)` of `ℚ[x, y]`. -/
noncomputable abbrev I : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {X 0 ^ 2 - X 1, X 1 ^ 2}

/-- The class of a polynomial. -/
noncomputable abbrev mk (p : MvPolynomial (Fin 2) ℚ) :
    FiniteDimensionalPolynomialQuotients 2 ℚ I :=
  Ideal.Quotient.mk I p

theorem g1 : (X 0 ^ 2 - X 1 : MvPolynomial (Fin 2) ℚ) ∈ I := Ideal.subset_span (by simp)

theorem g2 : (X 1 ^ 2 : MvPolynomial (Fin 2) ℚ) ∈ I := Ideal.subset_span (by simp)

theorem mul_mk (p q r : MvPolynomial (Fin 2) ℚ) (h : p * q - r ∈ I) :
    polynomialQuotientMultiplication 2 ℚ I (mk p) (mk q) = mk r := by
  rw [polynomialQuotientMultiplication, LinearMap.mul_apply', ← map_mul,
    Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  exact h

example : polynomialQuotientMultiplication 2 ℚ I (mk (X 0)) (mk (X 0)) = mk (X 1) :=
  mul_mk _ _ _ (by rw [← pow_two]; exact g1)

example : polynomialQuotientMultiplication 2 ℚ I (mk (X 0 * X 1)) (mk (X 0)) = 0 := by
  rw [← map_zero (Ideal.Quotient.mk I)]
  refine mul_mk _ _ _ ?_
  rw [show (X 0 * X 1 * X 0 - 0 : MvPolynomial (Fin 2) ℚ) = X 1 * (X 0 ^ 2 - X 1) + X 1 ^ 2 by
    ring]
  exact I.add_mem (I.mul_mem_left _ g1) g2

example : polynomialQuotientMultiplication 2 ℚ I (mk (1 + X 0)) (mk (1 + X 0 * X 1)) =
    mk (1 + X 0 + X 0 * X 1) := by
  refine mul_mk _ _ _ ?_
  rw [show ((1 + X 0) * (1 + X 0 * X 1) - (1 + X 0 + X 0 * X 1) : MvPolynomial (Fin 2) ℚ) =
    X 1 * (X 0 ^ 2 - X 1) + X 1 ^ 2 by ring]
  exact I.add_mem (I.mul_mem_left _ g1) g2

example : polynomialQuotientMultiplication 2 ℚ I (mk (2 + X 0 + 3 * X 1 + X 0 * X 1))
    (mk (2 + X 0 + 3 * X 1 + X 0 * X 1)) = mk (4 + 13 * X 1 + 4 * X 0 + 10 * X 0 * X 1) := by
  refine mul_mk _ _ _ ?_
  rw [show ((2 + X 0 + 3 * X 1 + X 0 * X 1) * (2 + X 0 + 3 * X 1 + X 0 * X 1) -
      (4 + 13 * X 1 + 4 * X 0 + 10 * X 0 * X 1) : MvPolynomial (Fin 2) ℚ) =
    (1 + 2 * X 1 + X 1 ^ 2) * (X 0 ^ 2 - X 1) + (11 + 6 * X 0 + X 1) * X 1 ^ 2 by ring]
  exact I.add_mem (I.mul_mem_left _ g1) (I.mul_mem_left _ g2)

/-- Squaring gives the coordinates of `u^2` in the basis `b`. -/
example {d : ℕ} (b : Basis (Fin d) ℚ (FiniteDimensionalPolynomialQuotients 2 ℚ I))
    (u : FiniteDimensionalPolynomialQuotients 2 ℚ I) (k : Fin d) :
    eval (b.repr u) (polynomialQuotientSquaring 2 ℚ I b k) = b.repr (u * u) k :=
  eval_diagonalPolynomial b b _ u k

end Catalogue.Tests.FiniteDimensionalPolynomialQuotients
