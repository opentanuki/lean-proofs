import Catalogue.TotalDegreeTruncatedPolynomialAlgebras
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.IntegerCertificate
import Mathlib.Basic.Complex.Basic

namespace TotalDegreeTruncatedPolynomialAlgebras.R004135
open OpenTanuki Catalogue

/-- The structure constants over the complex numbers are the cast of the integer ones. -/
theorem tensor_cast (r d : ℕ) : TotalDegreeTruncatedPolynomialAlgebras.tensor r d ℂ =
    fun a b c => ((TotalDegreeTruncatedPolynomialAlgebras.tensor r d ℤ a b c : ℤ) : ℂ) := by
  funext a b c
  simp only [TotalDegreeTruncatedPolynomialAlgebras.tensor, apply_ite (Int.cast : ℤ → ℂ),
    Int.cast_one, Int.cast_zero]

/-- First factors of a decomposition: `u_0 v_0`, `(u_0 + u_i)(v_0 + v_i)`, `u_i v_i`, `u_0 v_m` and
`u_m v_0` for the quadratic monomials `m`, and `(u_i + u_j)(v_i + v_j)` for `i < j`. -/
def facA : Fin 22 → Fin (totalDegreeMonomials 3 2).length → ℤ := ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      ![1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0],
      ![0, 1, 0, 1, 0, 0, 0, 0, 0, 0],
      ![0, 1, 1, 0, 0, 0, 0, 0, 0, 0]]

/-- Second factors. -/
def facB : Fin 22 → Fin (totalDegreeMonomials 3 2).length → ℤ := ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      ![1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0],
      ![0, 1, 0, 1, 0, 0, 0, 0, 0, 0],
      ![0, 1, 1, 0, 0, 0, 0, 0, 0, 0]]

/-- Output coefficients. -/
def facC : Fin 22 → Fin (totalDegreeMonomials 3 2).length → ℤ := ![![1, -1, -1, -1, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, -1, 0, 0, 0, -1, -1, 1],
      ![0, 0, -1, 0, 0, -1, 1, 0, -1, 0],
      ![0, -1, 0, 0, 1, -1, 0, -1, 0, 0],
      ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]


theorem main  :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.totalDegreeTruncatedPolynomialMultiplication 3 2 ℂ)) ≤ 22 := by
  have hb : StraightLine.quadraticComplexity
      (bilinearPolynomials (totalDegreeTruncatedPolynomialMultiplication 3 2 ℂ)) =
      StraightLine.quadraticComplexity
        (TotalDegreeTruncatedPolynomialAlgebras.tensor 3 2 ℂ).bilinearPolynomial :=
    Phase1.quadraticComplexity_bilinearPolynomials_structAlg _
  rw [hb, tensor_cast]
  exact (Tensor.quadraticComplexity_le_tensorRank _).trans
    (tensorRank_le_of_int ℂ (TotalDegreeTruncatedPolynomialAlgebras.tensor 3 2 ℤ) facA facB facC
      (by decide +kernel))

end TotalDegreeTruncatedPolynomialAlgebras.R004135