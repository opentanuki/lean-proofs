import Catalogue.MendelianGameticAlgebras
import Catalogue.RankHelpers.NonassociativeBounds
import Mathlib.Analysis.Complex.Basic

/-! Over the real numbers, multiplication in the gametic algebra `G(2)`, `e_i e_j = (e_i + e_j)/2`, has tensor rank
`3`. Three products suffice: `x_0 y_0`, `x_1 y_1` and `(x_0 + x_1)(y_0 + y_1)`. For a tensor with two terms
`a ⊗ b ⊗ c + a' ⊗ b' ⊗ c'` Cayley's hyperdeterminant is the square of `det(a, a') det(b, b') det(c, c')`; the
hyperdeterminant of `G(2)` vanishes, so one of the three determinants vanishes, and then the corresponding
flattening has rank at most one, while each flattening of `G(2)` has a nonzero `2 × 2` minor. -/

namespace MendelianGameticAlgebras.R004739
open OpenTanuki OpenTanuki.Phase1 Catalogue

set_option maxHeartbeats 8000000 in
/-- The gametic tensor `G(2)` has no decomposition with two terms. -/
theorem no_two (d : Decomposition (Tensor.gametic (R := ℝ) 2) 2) : False := by
  have e000 := d.coefficients 0 0 0
  have e001 := d.coefficients 0 0 1
  have e010 := d.coefficients 0 1 0
  have e011 := d.coefficients 0 1 1
  have e100 := d.coefficients 1 0 0
  have e101 := d.coefficients 1 0 1
  have e110 := d.coefficients 1 1 0
  have e111 := d.coefficients 1 1 1
  simp only [Tensor.gametic, Fin.sum_univ_two, Fin.isValue] at e000 e001 e010 e011 e100 e101 e110 e111
  norm_num at e000 e001 e010 e011 e100 e101 e110 e111
  have hD : (d.a 0 0 * d.b 0 0 * d.c 0 0 + d.a 1 0 * d.b 1 0 * d.c 1 0)^2*(d.a 0 1 * d.b 0 1 * d.c 0 1 + d.a 1 1 * d.b 1 1 * d.c 1 1)^2 + (d.a 0 0 * d.b 0 0 * d.c 0 1 + d.a 1 0 * d.b 1 0 * d.c 1 1)^2*(d.a 0 1 * d.b 0 1 * d.c 0 0 + d.a 1 1 * d.b 1 1 * d.c 1 0)^2 + (d.a 0 0 * d.b 0 1 * d.c 0 0 + d.a 1 0 * d.b 1 1 * d.c 1 0)^2*(d.a 0 1 * d.b 0 0 * d.c 0 1 + d.a 1 1 * d.b 1 0 * d.c 1 1)^2 + (d.a 0 1 * d.b 0 0 * d.c 0 0 + d.a 1 1 * d.b 1 0 * d.c 1 0)^2*(d.a 0 0 * d.b 0 1 * d.c 0 1 + d.a 1 0 * d.b 1 1 * d.c 1 1)^2 - 2*((d.a 0 0 * d.b 0 0 * d.c 0 0 + d.a 1 0 * d.b 1 0 * d.c 1 0)*(d.a 0 0 * d.b 0 0 * d.c 0 1 + d.a 1 0 * d.b 1 0 * d.c 1 1)*(d.a 0 1 * d.b 0 1 * d.c 0 0 + d.a 1 1 * d.b 1 1 * d.c 1 0)*(d.a 0 1 * d.b 0 1 * d.c 0 1 + d.a 1 1 * d.b 1 1 * d.c 1 1) + (d.a 0 0 * d.b 0 0 * d.c 0 0 + d.a 1 0 * d.b 1 0 * d.c 1 0)*(d.a 0 0 * d.b 0 1 * d.c 0 0 + d.a 1 0 * d.b 1 1 * d.c 1 0)*(d.a 0 1 * d.b 0 0 * d.c 0 1 + d.a 1 1 * d.b 1 0 * d.c 1 1)*(d.a 0 1 * d.b 0 1 * d.c 0 1 + d.a 1 1 * d.b 1 1 * d.c 1 1) + (d.a 0 0 * d.b 0 0 * d.c 0 0 + d.a 1 0 * d.b 1 0 * d.c 1 0)*(d.a 0 1 * d.b 0 0 * d.c 0 0 + d.a 1 1 * d.b 1 0 * d.c 1 0)*(d.a 0 0 * d.b 0 1 * d.c 0 1 + d.a 1 0 * d.b 1 1 * d.c 1 1)*(d.a 0 1 * d.b 0 1 * d.c 0 1 + d.a 1 1 * d.b 1 1 * d.c 1 1) + (d.a 0 0 * d.b 0 0 * d.c 0 1 + d.a 1 0 * d.b 1 0 * d.c 1 1)*(d.a 0 0 * d.b 0 1 * d.c 0 0 + d.a 1 0 * d.b 1 1 * d.c 1 0)*(d.a 0 1 * d.b 0 0 * d.c 0 1 + d.a 1 1 * d.b 1 0 * d.c 1 1)*(d.a 0 1 * d.b 0 1 * d.c 0 0 + d.a 1 1 * d.b 1 1 * d.c 1 0) + (d.a 0 0 * d.b 0 0 * d.c 0 1 + d.a 1 0 * d.b 1 0 * d.c 1 1)*(d.a 0 1 * d.b 0 0 * d.c 0 0 + d.a 1 1 * d.b 1 0 * d.c 1 0)*(d.a 0 0 * d.b 0 1 * d.c 0 1 + d.a 1 0 * d.b 1 1 * d.c 1 1)*(d.a 0 1 * d.b 0 1 * d.c 0 0 + d.a 1 1 * d.b 1 1 * d.c 1 0) + (d.a 0 0 * d.b 0 1 * d.c 0 0 + d.a 1 0 * d.b 1 1 * d.c 1 0)*(d.a 0 1 * d.b 0 0 * d.c 0 0 + d.a 1 1 * d.b 1 0 * d.c 1 0)*(d.a 0 0 * d.b 0 1 * d.c 0 1 + d.a 1 0 * d.b 1 1 * d.c 1 1)*(d.a 0 1 * d.b 0 0 * d.c 0 1 + d.a 1 1 * d.b 1 0 * d.c 1 1)) + 4*((d.a 0 0 * d.b 0 0 * d.c 0 0 + d.a 1 0 * d.b 1 0 * d.c 1 0)*(d.a 0 0 * d.b 0 1 * d.c 0 1 + d.a 1 0 * d.b 1 1 * d.c 1 1)*(d.a 0 1 * d.b 0 0 * d.c 0 1 + d.a 1 1 * d.b 1 0 * d.c 1 1)*(d.a 0 1 * d.b 0 1 * d.c 0 0 + d.a 1 1 * d.b 1 1 * d.c 1 0) + (d.a 0 0 * d.b 0 0 * d.c 0 1 + d.a 1 0 * d.b 1 0 * d.c 1 1)*(d.a 0 0 * d.b 0 1 * d.c 0 0 + d.a 1 0 * d.b 1 1 * d.c 1 0)*(d.a 0 1 * d.b 0 0 * d.c 0 0 + d.a 1 1 * d.b 1 0 * d.c 1 0)*(d.a 0 1 * d.b 0 1 * d.c 0 1 + d.a 1 1 * d.b 1 1 * d.c 1 1)) = 0 := by
    rw [← e000, ← e001, ← e010, ← e011, ← e100, ← e101, ← e110, ← e111]
    norm_num
  have hkey : (((d.a 0 0)*(d.a 1 1) - (d.a 0 1)*(d.a 1 0)) * ((d.b 0 0)*(d.b 1 1) - (d.b 0 1)*(d.b 1 0)) * ((d.c 0 0)*(d.c 1 1) - (d.c 0 1)*(d.c 1 0))) ^ 2 = (d.a 0 0 * d.b 0 0 * d.c 0 0 + d.a 1 0 * d.b 1 0 * d.c 1 0)^2*(d.a 0 1 * d.b 0 1 * d.c 0 1 + d.a 1 1 * d.b 1 1 * d.c 1 1)^2 + (d.a 0 0 * d.b 0 0 * d.c 0 1 + d.a 1 0 * d.b 1 0 * d.c 1 1)^2*(d.a 0 1 * d.b 0 1 * d.c 0 0 + d.a 1 1 * d.b 1 1 * d.c 1 0)^2 + (d.a 0 0 * d.b 0 1 * d.c 0 0 + d.a 1 0 * d.b 1 1 * d.c 1 0)^2*(d.a 0 1 * d.b 0 0 * d.c 0 1 + d.a 1 1 * d.b 1 0 * d.c 1 1)^2 + (d.a 0 1 * d.b 0 0 * d.c 0 0 + d.a 1 1 * d.b 1 0 * d.c 1 0)^2*(d.a 0 0 * d.b 0 1 * d.c 0 1 + d.a 1 0 * d.b 1 1 * d.c 1 1)^2 - 2*((d.a 0 0 * d.b 0 0 * d.c 0 0 + d.a 1 0 * d.b 1 0 * d.c 1 0)*(d.a 0 0 * d.b 0 0 * d.c 0 1 + d.a 1 0 * d.b 1 0 * d.c 1 1)*(d.a 0 1 * d.b 0 1 * d.c 0 0 + d.a 1 1 * d.b 1 1 * d.c 1 0)*(d.a 0 1 * d.b 0 1 * d.c 0 1 + d.a 1 1 * d.b 1 1 * d.c 1 1) + (d.a 0 0 * d.b 0 0 * d.c 0 0 + d.a 1 0 * d.b 1 0 * d.c 1 0)*(d.a 0 0 * d.b 0 1 * d.c 0 0 + d.a 1 0 * d.b 1 1 * d.c 1 0)*(d.a 0 1 * d.b 0 0 * d.c 0 1 + d.a 1 1 * d.b 1 0 * d.c 1 1)*(d.a 0 1 * d.b 0 1 * d.c 0 1 + d.a 1 1 * d.b 1 1 * d.c 1 1) + (d.a 0 0 * d.b 0 0 * d.c 0 0 + d.a 1 0 * d.b 1 0 * d.c 1 0)*(d.a 0 1 * d.b 0 0 * d.c 0 0 + d.a 1 1 * d.b 1 0 * d.c 1 0)*(d.a 0 0 * d.b 0 1 * d.c 0 1 + d.a 1 0 * d.b 1 1 * d.c 1 1)*(d.a 0 1 * d.b 0 1 * d.c 0 1 + d.a 1 1 * d.b 1 1 * d.c 1 1) + (d.a 0 0 * d.b 0 0 * d.c 0 1 + d.a 1 0 * d.b 1 0 * d.c 1 1)*(d.a 0 0 * d.b 0 1 * d.c 0 0 + d.a 1 0 * d.b 1 1 * d.c 1 0)*(d.a 0 1 * d.b 0 0 * d.c 0 1 + d.a 1 1 * d.b 1 0 * d.c 1 1)*(d.a 0 1 * d.b 0 1 * d.c 0 0 + d.a 1 1 * d.b 1 1 * d.c 1 0) + (d.a 0 0 * d.b 0 0 * d.c 0 1 + d.a 1 0 * d.b 1 0 * d.c 1 1)*(d.a 0 1 * d.b 0 0 * d.c 0 0 + d.a 1 1 * d.b 1 0 * d.c 1 0)*(d.a 0 0 * d.b 0 1 * d.c 0 1 + d.a 1 0 * d.b 1 1 * d.c 1 1)*(d.a 0 1 * d.b 0 1 * d.c 0 0 + d.a 1 1 * d.b 1 1 * d.c 1 0) + (d.a 0 0 * d.b 0 1 * d.c 0 0 + d.a 1 0 * d.b 1 1 * d.c 1 0)*(d.a 0 1 * d.b 0 0 * d.c 0 0 + d.a 1 1 * d.b 1 0 * d.c 1 0)*(d.a 0 0 * d.b 0 1 * d.c 0 1 + d.a 1 0 * d.b 1 1 * d.c 1 1)*(d.a 0 1 * d.b 0 0 * d.c 0 1 + d.a 1 1 * d.b 1 0 * d.c 1 1)) + 4*((d.a 0 0 * d.b 0 0 * d.c 0 0 + d.a 1 0 * d.b 1 0 * d.c 1 0)*(d.a 0 0 * d.b 0 1 * d.c 0 1 + d.a 1 0 * d.b 1 1 * d.c 1 1)*(d.a 0 1 * d.b 0 0 * d.c 0 1 + d.a 1 1 * d.b 1 0 * d.c 1 1)*(d.a 0 1 * d.b 0 1 * d.c 0 0 + d.a 1 1 * d.b 1 1 * d.c 1 0) + (d.a 0 0 * d.b 0 0 * d.c 0 1 + d.a 1 0 * d.b 1 0 * d.c 1 1)*(d.a 0 0 * d.b 0 1 * d.c 0 0 + d.a 1 0 * d.b 1 1 * d.c 1 0)*(d.a 0 1 * d.b 0 0 * d.c 0 0 + d.a 1 1 * d.b 1 0 * d.c 1 0)*(d.a 0 1 * d.b 0 1 * d.c 0 1 + d.a 1 1 * d.b 1 1 * d.c 1 1)) := by ring
  rw [hD] at hkey
  have h3 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hkey
  have hma : (d.a 0 0 * d.b 0 0 * d.c 0 0 + d.a 1 0 * d.b 1 0 * d.c 1 0)*(d.a 0 1 * d.b 0 1 * d.c 0 1 + d.a 1 1 * d.b 1 1 * d.c 1 1) - (d.a 0 0 * d.b 0 1 * d.c 0 1 + d.a 1 0 * d.b 1 1 * d.c 1 1)*(d.a 0 1 * d.b 0 0 * d.c 0 0 + d.a 1 1 * d.b 1 0 * d.c 1 0) = ((d.a 0 0)*(d.a 1 1) - (d.a 0 1)*(d.a 1 0)) * ((d.b 0 0)*(d.b 1 1)*(d.c 0 0)*(d.c 1 1) - (d.b 0 1)*(d.b 1 0)*(d.c 0 1)*(d.c 1 0)) := by ring
  have hmb : (d.a 0 0 * d.b 0 0 * d.c 0 0 + d.a 1 0 * d.b 1 0 * d.c 1 0)*(d.a 0 1 * d.b 0 1 * d.c 0 1 + d.a 1 1 * d.b 1 1 * d.c 1 1) - (d.a 0 1 * d.b 0 0 * d.c 0 1 + d.a 1 1 * d.b 1 0 * d.c 1 1)*(d.a 0 0 * d.b 0 1 * d.c 0 0 + d.a 1 0 * d.b 1 1 * d.c 1 0) = ((d.b 0 0)*(d.b 1 1) - (d.b 0 1)*(d.b 1 0)) * ((d.a 0 0)*(d.a 1 1)*(d.c 0 0)*(d.c 1 1) - (d.a 0 1)*(d.a 1 0)*(d.c 0 1)*(d.c 1 0)) := by ring
  have hmc : (d.a 0 0 * d.b 0 0 * d.c 0 0 + d.a 1 0 * d.b 1 0 * d.c 1 0)*(d.a 0 1 * d.b 0 1 * d.c 0 1 + d.a 1 1 * d.b 1 1 * d.c 1 1) - (d.a 0 1 * d.b 0 1 * d.c 0 0 + d.a 1 1 * d.b 1 1 * d.c 1 0)*(d.a 0 0 * d.b 0 0 * d.c 0 1 + d.a 1 0 * d.b 1 0 * d.c 1 1) = ((d.c 0 0)*(d.c 1 1) - (d.c 0 1)*(d.c 1 0)) * ((d.a 0 0)*(d.a 1 1)*(d.b 0 0)*(d.b 1 1) - (d.a 0 1)*(d.a 1 0)*(d.b 0 1)*(d.b 1 0)) := by ring
  rw [← e000, ← e111, ← e011, ← e100] at hma
  rw [← e000, ← e111, ← e101, ← e010] at hmb
  rw [← e000, ← e111, ← e110, ← e001] at hmc
  norm_num at hma hmb hmc
  rcases mul_eq_zero.mp h3 with h12 | hc
  · rcases mul_eq_zero.mp h12 with ha | hb
    · rw [ha, zero_mul] at hma
      norm_num at hma
    · rw [hb, zero_mul] at hmb
      norm_num at hmb
  · rw [hc, zero_mul] at hmc
    norm_num at hmc

theorem main [Invertible (2 : ℝ)] :
    OpenTanuki.bilinearRank (Catalogue.mendelianGameticMultiplication 2 ℝ) = 3 := by
  have e : OpenTanuki.bilinearRank (Catalogue.mendelianGameticMultiplication 2 ℝ) =
      tensorRank (Tensor.gametic (R := ℝ) 2) := algebraRank_structAlg _
  rw [e]
  refine le_antisymm ?_ ?_
  · exact tensorRank_le
      { a := ![![1, 0], ![0, 1], ![1, 1]]
        b := ![![1, 0], ![0, 1], ![1, 1]]
        c := ![![1 / 2, -1 / 2], ![-1 / 2, 1 / 2], ![1 / 2, 1 / 2]]
        coefficients := by
          intro i j o
          fin_cases i <;> fin_cases j <;> fin_cases o <;>
            simp [Tensor.gametic, Fin.sum_univ_succ] <;> norm_num }
  · rw [le_tensorRank_iff]
    intro r d
    by_contra hr
    exact no_two (by
      have hd := d.extend (2 - r)
      rwa [show r + (2 - r) = 2 by omega] at hd)

end MendelianGameticAlgebras.R004739