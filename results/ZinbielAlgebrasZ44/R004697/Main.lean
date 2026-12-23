import OpenTanuki.Catalogue.LeibnizZinbiel
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, multiplication in the Zinbiel algebra `Z⁴₄(2)` has border rank 2. An
integer decomposition with 2 terms gives the upper bound, and a 2 × 2 submatrix of the third
flattening with an integer inverse up to the factor 1 gives the lower bound. -/

namespace ZinbielAlgebrasZ44.R004697

open OpenTanuki

private def leftZ : Fin 2 → Fin 4 → ℤ := ![![1, -2, 0, 0], ![1, -1, 0, 0]]

private def middleZ : Fin 2 → Fin 4 → ℤ := ![![1, 0, 0, 0], ![0, 1, 0, 0]]

private def rightZ : Fin 2 → Fin 4 → ℤ := ![![0, 0, 1, 0], ![0, 0, 0, 1]]

private def rowsZ : Fin 2 → Fin 4 := ![2, 3]

private def colsZ : Fin 2 → Fin 4 × Fin 4 := ![(0, 0), (0, 1)]

private def inverseZ : Fin 2 → Fin 2 → ℤ := ![![1, 0], ![0, 1]]

/-- Over the complex numbers, multiplication in the Zinbiel algebra `Z⁴₄(2)` has border rank 2. -/
theorem main : borderRank (Tensor.zinbielZ44 (R := ℂ) 2) = 2 := by
  have e : Tensor.zinbielZ44 (R := ℂ) 2 = fun i j o => ((Tensor.zinbielZ44 (R := ℤ) 2) i j o : ℂ) := by
    rw [Tensor.zinbielZ44_cast ℂ 2]
    simp
  rw [e]
  exact (rank_eq_of_bounds _ (tensorRank_le_of_int ℂ _ leftZ middleZ rightZ (by decide +kernel))
    (le_borderRank_of_int_third ℂ (Tensor.zinbielZ44 (R := ℤ) 2) rowsZ colsZ inverseZ 1 (by decide +kernel)
      (by norm_num))).2

end ZinbielAlgebrasZ44.R004697
