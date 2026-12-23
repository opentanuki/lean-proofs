import OpenTanuki.Catalogue.AlmostAbelian
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, the Lie bracket of the 5-dimensional almost-abelian Lie algebra with
the nilpotent shift has border rank 4. A degeneration of length 4 gives the upper bound, and a
triangular minor of the first flattening gives the lower bound. -/

namespace AlmostAbelianLieAlgebras.R004813

open OpenTanuki

private def matrixZ : Fin 4 → Fin 4 → ℤ := ![![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]]

private def leftZ : Fin 3 → Fin 4 → ℤ := ![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

private def rightZ : Fin 3 → Fin 4 → ℤ := ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]]

private def rowsZ : Fin 4 → Fin 5 := ![0, 1, 2, 3]

private def colsZ : Fin 4 → Fin 5 × Fin 5 := ![(1, 2), (0, 2), (0, 3), (0, 4)]

/-- Over the complex numbers, the Lie bracket of the 5-dimensional almost-abelian Lie algebra with
the nilpotent shift has border rank 4. -/
theorem main :
    borderRank (Tensor.almostAbelian !![(0 : ℂ), 0, 0, 0; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0]) = 4 := by
  have h := Tensor.borderRank_almostAbelian_int ℂ matrixZ leftZ rightZ (by decide) rowsZ colsZ
    (by decide) (by decide)
  convert h using 3
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixZ]

end AlmostAbelianLieAlgebras.R004813
