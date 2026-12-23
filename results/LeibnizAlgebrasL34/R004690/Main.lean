import OpenTanuki.Catalogue.LeibnizZinbiel
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, multiplication in the Leibniz algebra `L³₄(1)` has tensor rank 3. An
integer decomposition with 3 terms gives the upper bound, and a 3 × 3 submatrix of the first
flattening with an integer inverse up to the factor 1 gives the lower bound. -/

namespace LeibnizAlgebrasL34.R004690

open OpenTanuki

private def leftZ : Fin 3 → Fin 3 → ℤ := ![![1, 0, 1], ![0, 1, 0], ![0, 0, 1]]

private def middleZ : Fin 3 → Fin 3 → ℤ := ![![0, 0, 1], ![0, 0, 1], ![0, 1, 0]]

private def rightZ : Fin 3 → Fin 3 → ℤ := ![![1, 0, 0], ![0, 1, 0], ![0, -1, 0]]

private def rowsZ : Fin 3 → Fin 3 := ![0, 1, 2]

private def colsZ : Fin 3 → Fin 3 × Fin 3 := ![(2, 0), (2, 1), (1, 1)]

private def inverseZ : Fin 3 → Fin 3 → ℤ := ![![1, 0, 0], ![0, 1, 0], ![1, 0, -1]]

/-- Over the complex numbers, multiplication in the Leibniz algebra `L³₄(1)` has tensor rank 3. -/
theorem main : tensorRank (Tensor.leibnizL34 (R := ℂ) 1) = 3 := by
  have e : Tensor.leibnizL34 (R := ℂ) 1 = fun i j o => ((Tensor.leibnizL34 (R := ℤ) 1) i j o : ℂ) := by
    rw [Tensor.leibnizL34_cast ℂ 1]
    simp
  rw [e]
  exact (rank_eq_of_bounds _ (tensorRank_le_of_int ℂ _ leftZ middleZ rightZ (by decide +kernel))
    (le_borderRank_of_int_first ℂ (Tensor.leibnizL34 (R := ℤ) 1) rowsZ colsZ inverseZ 1 (by decide +kernel)
      (by norm_num))).1

end LeibnizAlgebrasL34.R004690
