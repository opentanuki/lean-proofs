import Mathlib.Basic.Complex.Basic
import Catalogue.MatrixAlgebras
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount

namespace MatrixAlgebras.R001644
open OpenTanuki Catalogue

/-- Outputs, and inputs minus outputs, for `⟨m, n, p⟩` with `m, n, p ≥ 1`. -/
theorem mm_lower (R : Type) [Field R] (m n p : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hp : 1 ≤ p) :
    max (m * p) (m * n + n * p - m * p) ≤ OpenTanuki.StraightLine.totalComplexity
      (OpenTanuki.coordinatePolynomials (Catalogue.matrixMultiplication R m n p)) := by
  rw [coordinatePolynomials_of_eval _ _ fun _ _ => rfl]
  have h₁ := Tensor.le_totalComplexity_matMul R m n p hn
  have h₂ := Tensor.add_le_totalComplexity_matMul (R := R) m n p hm hp
  omega

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 2) :
    60 ≤ OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomials (Catalogue.matrixMultiplication R 2 6 12)) := by
  have _hcard := hcard
  have h := mm_lower R 2 6 12 (by norm_num) (by norm_num) (by norm_num)
  omega

end MatrixAlgebras.R001644