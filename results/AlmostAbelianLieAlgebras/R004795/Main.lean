import OpenTanuki.Catalogue.AlmostAbelian
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, the Lie bracket of the 2-dimensional almost-abelian Lie algebra with
`D = (1)` has border rank 2. A degeneration of length 2 gives the upper bound, and a triangular
minor of the first flattening gives the lower bound. -/

namespace AlmostAbelianLieAlgebras.R004795

open OpenTanuki

private def matrixZ : Fin 1 → Fin 1 → ℤ := ![![1]]

private def leftZ : Fin 1 → Fin 1 → ℤ := ![![1]]

private def rightZ : Fin 1 → Fin 1 → ℤ := ![![1]]

private def rowsZ : Fin 2 → Fin 2 := ![0, 1]

private def colsZ : Fin 2 → Fin 2 × Fin 2 := ![(1, 1), (0, 1)]

/-- Over the complex numbers, the Lie bracket of the 2-dimensional almost-abelian Lie algebra with
`D = (1)` has border rank 2. -/
theorem main :
    borderRank (Tensor.almostAbelian !![(1 : ℂ)]) = 2 := by
  have h := Tensor.borderRank_almostAbelian_int ℂ matrixZ leftZ rightZ (by decide) rowsZ colsZ
    (by decide) (by decide)
  convert h using 3
  ext i j
  fin_cases i; fin_cases j; simp [matrixZ]

end AlmostAbelianLieAlgebras.R004795
