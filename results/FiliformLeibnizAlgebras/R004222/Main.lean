import OpenTanuki.Catalogue.LeibnizZinbiel
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, multiplication in the one-parametric filiform Leibniz algebra of
dimension 5 with `θ = 1` has border rank 4. An integer decomposition with 4 terms gives the upper
bound, and a 4 × 4 submatrix of the first flattening with an integer inverse up to the factor 1
gives the lower bound. -/

namespace FiliformLeibnizAlgebras.R004222

open OpenTanuki

private def leftZ : Fin 4 → Fin 5 → ℤ := ![![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![1, 0, 0, 0, 0]]

private def middleZ : Fin 4 → Fin 5 → ℤ := ![![1, 0, 0, 0, 0], ![1, 0, 0, 0, 0], ![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0]]

private def rightZ : Fin 4 → Fin 5 → ℤ := ![![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, 0, 1]]

private def rowsZ : Fin 4 → Fin 5 := ![0, 1, 2, 3]

private def colsZ : Fin 4 → Fin 5 × Fin 5 := ![(1, 4), (0, 2), (0, 3), (0, 4)]

private def inverseZ : Fin 4 → Fin 4 → ℤ := ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

/-- Over the complex numbers, multiplication in the one-parametric filiform Leibniz algebra of
dimension 5 with `θ = 1` has border rank 4. -/
theorem main : borderRank (Tensor.filiformLeibniz (R := ℂ) 5 1) = 4 := by
  have e : Tensor.filiformLeibniz (R := ℂ) 5 1 = fun i j o => ((Tensor.filiformLeibniz (R := ℤ) 5 1) i j o : ℂ) := by
    rw [Tensor.filiformLeibniz_cast ℂ 5 1]
    simp
  rw [e]
  exact (rank_eq_of_bounds _ (tensorRank_le_of_int ℂ _ leftZ middleZ rightZ (by decide +kernel))
    (le_borderRank_of_int_first ℂ (Tensor.filiformLeibniz (R := ℤ) 5 1) rowsZ colsZ inverseZ 1 (by decide +kernel)
      (by norm_num))).2

end FiliformLeibnizAlgebras.R004222
