import OpenTanuki.Standard.WalshHadamard
import Mathlib.Analysis.Complex.Basic

/-! Morgenstern's bound for the Walsh–Hadamard transform over the complex numbers: a linear
straight-line program whose scalar multiplications use scalars of absolute value at most one
needs at least `n · 2ⁿ⁻¹` additions and subtractions to compute the transform of length
`2ⁿ`. -/

namespace ElementaryAbelianTwoGroupAlgebras.MorgensternComplex

open OpenTanuki StraightLine MvPolynomial

/-- A linear program over `ℂ` with scalars of absolute value at most one that computes the
Walsh–Hadamard transform of length `2ⁿ` uses at least `n · 2ⁿ⁻¹` additions and subtractions. -/
theorem main (n m : ℕ) (P : Program ℂ (2 ^ n) m) (hP : P.BoundedLinear 1)
    (outs : Fin (2 ^ n) → Fin m)
    (h : P.Computes outs fun i => ∑ j, (walshHadamard n : Matrix _ _ ℂ) i j • X j) :
    n * 2 ^ (n - 1) ≤ P.cost Costs.additive :=
  walshHadamard_le_additive_cost P hP outs h

end ElementaryAbelianTwoGroupAlgebras.MorgensternComplex
