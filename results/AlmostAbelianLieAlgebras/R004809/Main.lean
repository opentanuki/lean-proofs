import OpenTanuki.Catalogue.AlmostAbelian
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, the Lie bracket of the 4-dimensional almost-abelian Lie algebra with
the nilpotent shift has border rank 3. A degeneration of length 3 gives the upper bound, and a
triangular minor of the first flattening gives the lower bound. -/

namespace AlmostAbelianLieAlgebras.R004809

open OpenTanuki

private def matrixZ : Fin 3 → Fin 3 → ℤ := ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0]]

private def leftZ : Fin 2 → Fin 3 → ℤ := ![![0, 1, 0], ![0, 0, 1]]

private def rightZ : Fin 2 → Fin 3 → ℤ := ![![1, 0, 0], ![0, 1, 0]]

private def rowsZ : Fin 3 → Fin 4 := ![0, 1, 2]

private def colsZ : Fin 3 → Fin 4 × Fin 4 := ![(1, 2), (0, 2), (0, 3)]

/-- Over the complex numbers, the Lie bracket of the 4-dimensional almost-abelian Lie algebra with
the nilpotent shift has border rank 3. -/
theorem main :
    borderRank (Tensor.almostAbelian !![(0 : ℂ), 0, 0; 1, 0, 0; 0, 1, 0]) = 3 := by
  have h := Tensor.borderRank_almostAbelian_int ℂ matrixZ leftZ rightZ (by decide) rowsZ colsZ
    (by decide) (by decide)
  convert h using 3
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixZ]

end AlmostAbelianLieAlgebras.R004809
