import OpenTanuki.Catalogue.LeibnizZinbiel
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, multiplication in the Zinbiel algebra `Z⁴₅(1)` has tensor rank 3. An
integer decomposition with 3 terms gives the upper bound, and a 3 × 3 submatrix of the first
flattening with an integer inverse up to the factor 2 gives the lower bound. -/

namespace ZinbielAlgebrasZ45.R004698

open OpenTanuki

private def leftZ : Fin 3 → Fin 4 → ℤ := ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]]

private def middleZ : Fin 3 → Fin 4 → ℤ := ![![1, 1, 0, 0], ![-1, 1, 0, 0], ![0, 0, 1, 0]]

private def rightZ : Fin 3 → Fin 4 → ℤ := ![![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 0, 0, 1]]

private def rowsZ : Fin 3 → Fin 4 := ![0, 1, 2]

private def colsZ : Fin 3 → Fin 4 × Fin 4 := ![(0, 3), (1, 3), (2, 3)]

private def inverseZ : Fin 3 → Fin 3 → ℤ := ![![1, -1, 0], ![1, 1, 0], ![0, 0, 2]]

/-- Over the complex numbers, multiplication in the Zinbiel algebra `Z⁴₅(1)` has tensor rank 3. -/
theorem main : tensorRank (Tensor.zinbielZ45 (R := ℂ) 1) = 3 := by
  have e : Tensor.zinbielZ45 (R := ℂ) 1 = fun i j o => ((Tensor.zinbielZ45 (R := ℤ) 1) i j o : ℂ) := by
    rw [Tensor.zinbielZ45_cast ℂ 1]
    simp
  rw [e]
  exact (rank_eq_of_bounds _ (tensorRank_le_of_int ℂ _ leftZ middleZ rightZ (by decide +kernel))
    (le_borderRank_of_int_first ℂ (Tensor.zinbielZ45 (R := ℤ) 1) rowsZ colsZ inverseZ 2 (by decide +kernel)
      (by norm_num))).1

end ZinbielAlgebrasZ45.R004698
