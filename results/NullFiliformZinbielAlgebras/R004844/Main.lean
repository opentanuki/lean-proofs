import Catalogue.NullFiliformZinbielAlgebras
import Catalogue.RankHelpers.NonassociativeBounds
import Mathlib.Analysis.Complex.Basic

/-! Over the complex numbers, multiplication in the null-filiform Zinbiel algebra `Z^3_1`, `e_1 e_1 = e_2`,
`e_1 e_2 = e_3`, `e_2 e_1 = 2 e_3`, has tensor rank `3`. The three products give the upper bound. A decomposition
with two terms restricts to the `2 × 2 × 2` subtensor on `e_1, e_2` in the factors and `e_2, e_3` in the product;
for two terms Cayley's hyperdeterminant is the square of `det(a, a') det(b, b') det(c, c')`, the hyperdeterminant of
this subtensor vanishes, and each of its flattenings has a nonzero `2 × 2` minor, a contradiction. -/

namespace NullFiliformZinbielAlgebras.R004844
open OpenTanuki OpenTanuki.Phase1 Catalogue

/-- The restriction of a decomposition to the `2 × 2 × 2` subtensor. -/
def restrict {r : ℕ} (d : Decomposition (NullFiliformZinbielAlgebras.tensor 3 ℂ) r) :
    Decomposition (fun i j k => NullFiliformZinbielAlgebras.tensor 3 ℂ (![0, 1] i) (![0, 1] j) (![1, 2] k) : Tensor 2 2 2 ℂ) r where
  a t i := d.a t (![0, 1] i)
  b t j := d.b t (![0, 1] j)
  c t k := d.c t (![1, 2] k)
  coefficients _ _ _ := d.coefficients _ _ _

set_option maxHeartbeats 8000000 in
/-- The subtensor has no decomposition with two terms. -/
theorem no_two (d : Decomposition (fun i j k => NullFiliformZinbielAlgebras.tensor 3 ℂ (![0, 1] i) (![0, 1] j) (![1, 2] k) : Tensor 2 2 2 ℂ) 2) : False := by
  have e000 := d.coefficients 0 0 0
  have e001 := d.coefficients 0 0 1
  have e010 := d.coefficients 0 1 0
  have e011 := d.coefficients 0 1 1
  have e100 := d.coefficients 1 0 0
  have e101 := d.coefficients 1 0 1
  have e110 := d.coefficients 1 1 0
  have e111 := d.coefficients 1 1 1
  simp only [NullFiliformZinbielAlgebras.tensor, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one] at e000 e001 e010 e011 e100 e101 e110 e111
  norm_num at e000 e001 e010 e011 e100 e101 e110 e111
  have hD : (d.a 0 0 * d.b 0 0 * d.c 0 0 + d.a 1 0 * d.b 1 0 * d.c 1 0)^2*(d.a 0 1 * d.b 0 1 * d.c 0 1 + d.a 1 1 * d.b 1 1 * d.c 1 1)^2 - 2*(d.a 0 0 * d.b 0 0 * d.c 0 0 + d.a 1 0 * d.b 1 0 * d.c 1 0)*(d.a 0 0 * d.b 0 0 * d.c 0 1 + d.a 1 0 * d.b 1 0 * d.c 1 1)*(d.a 0 1 * d.b 0 1 * d.c 0 0 + d.a 1 1 * d.b 1 1 * d.c 1 0)*(d.a 0 1 * d.b 0 1 * d.c 0 1 + d.a 1 1 * d.b 1 1 * d.c 1 1) - 2*(d.a 0 0 * d.b 0 0 * d.c 0 0 + d.a 1 0 * d.b 1 0 * d.c 1 0)*(d.a 0 0 * d.b 0 1 * d.c 0 0 + d.a 1 0 * d.b 1 1 * d.c 1 0)*(d.a 0 1 * d.b 0 0 * d.c 0 1 + d.a 1 1 * d.b 1 0 * d.c 1 1)*(d.a 0 1 * d.b 0 1 * d.c 0 1 + d.a 1 1 * d.b 1 1 * d.c 1 1) - 2*(d.a 0 0 * d.b 0 0 * d.c 0 0 + d.a 1 0 * d.b 1 0 * d.c 1 0)*(d.a 0 0 * d.b 0 1 * d.c 0 1 + d.a 1 0 * d.b 1 1 * d.c 1 1)*(d.a 0 1 * d.b 0 0 * d.c 0 0 + d.a 1 1 * d.b 1 0 * d.c 1 0)*(d.a 0 1 * d.b 0 1 * d.c 0 1 + d.a 1 1 * d.b 1 1 * d.c 1 1) + 4*(d.a 0 0 * d.b 0 0 * d.c 0 0 + d.a 1 0 * d.b 1 0 * d.c 1 0)*(d.a 0 0 * d.b 0 1 * d.c 0 1 + d.a 1 0 * d.b 1 1 * d.c 1 1)*(d.a 0 1 * d.b 0 0 * d.c 0 1 + d.a 1 1 * d.b 1 0 * d.c 1 1)*(d.a 0 1 * d.b 0 1 * d.c 0 0 + d.a 1 1 * d.b 1 1 * d.c 1 0) + (d.a 0 0 * d.b 0 0 * d.c 0 1 + d.a 1 0 * d.b 1 0 * d.c 1 1)^2*(d.a 0 1 * d.b 0 1 * d.c 0 0 + d.a 1 1 * d.b 1 1 * d.c 1 0)^2 + 4*(d.a 0 0 * d.b 0 0 * d.c 0 1 + d.a 1 0 * d.b 1 0 * d.c 1 1)*(d.a 0 0 * d.b 0 1 * d.c 0 0 + d.a 1 0 * d.b 1 1 * d.c 1 0)*(d.a 0 1 * d.b 0 0 * d.c 0 0 + d.a 1 1 * d.b 1 0 * d.c 1 0)*(d.a 0 1 * d.b 0 1 * d.c 0 1 + d.a 1 1 * d.b 1 1 * d.c 1 1) - 2*(d.a 0 0 * d.b 0 0 * d.c 0 1 + d.a 1 0 * d.b 1 0 * d.c 1 1)*(d.a 0 0 * d.b 0 1 * d.c 0 0 + d.a 1 0 * d.b 1 1 * d.c 1 0)*(d.a 0 1 * d.b 0 0 * d.c 0 1 + d.a 1 1 * d.b 1 0 * d.c 1 1)*(d.a 0 1 * d.b 0 1 * d.c 0 0 + d.a 1 1 * d.b 1 1 * d.c 1 0) - 2*(d.a 0 0 * d.b 0 0 * d.c 0 1 + d.a 1 0 * d.b 1 0 * d.c 1 1)*(d.a 0 0 * d.b 0 1 * d.c 0 1 + d.a 1 0 * d.b 1 1 * d.c 1 1)*(d.a 0 1 * d.b 0 0 * d.c 0 0 + d.a 1 1 * d.b 1 0 * d.c 1 0)*(d.a 0 1 * d.b 0 1 * d.c 0 0 + d.a 1 1 * d.b 1 1 * d.c 1 0) + (d.a 0 0 * d.b 0 1 * d.c 0 0 + d.a 1 0 * d.b 1 1 * d.c 1 0)^2*(d.a 0 1 * d.b 0 0 * d.c 0 1 + d.a 1 1 * d.b 1 0 * d.c 1 1)^2 - 2*(d.a 0 0 * d.b 0 1 * d.c 0 0 + d.a 1 0 * d.b 1 1 * d.c 1 0)*(d.a 0 0 * d.b 0 1 * d.c 0 1 + d.a 1 0 * d.b 1 1 * d.c 1 1)*(d.a 0 1 * d.b 0 0 * d.c 0 0 + d.a 1 1 * d.b 1 0 * d.c 1 0)*(d.a 0 1 * d.b 0 0 * d.c 0 1 + d.a 1 1 * d.b 1 0 * d.c 1 1) + (d.a 0 0 * d.b 0 1 * d.c 0 1 + d.a 1 0 * d.b 1 1 * d.c 1 1)^2*(d.a 0 1 * d.b 0 0 * d.c 0 0 + d.a 1 1 * d.b 1 0 * d.c 1 0)^2 = 0 := by
    rw [← e000, ← e001, ← e010, ← e011, ← e100, ← e101, ← e110, ← e111]
    norm_num
  have hkey : (((d.a 0 0)*(d.a 1 1) - (d.a 0 1)*(d.a 1 0)) * ((d.b 0 0)*(d.b 1 1) - (d.b 0 1)*(d.b 1 0)) * ((d.c 0 0)*(d.c 1 1) - (d.c 0 1)*(d.c 1 0))) ^ 2 = (d.a 0 0 * d.b 0 0 * d.c 0 0 + d.a 1 0 * d.b 1 0 * d.c 1 0)^2*(d.a 0 1 * d.b 0 1 * d.c 0 1 + d.a 1 1 * d.b 1 1 * d.c 1 1)^2 - 2*(d.a 0 0 * d.b 0 0 * d.c 0 0 + d.a 1 0 * d.b 1 0 * d.c 1 0)*(d.a 0 0 * d.b 0 0 * d.c 0 1 + d.a 1 0 * d.b 1 0 * d.c 1 1)*(d.a 0 1 * d.b 0 1 * d.c 0 0 + d.a 1 1 * d.b 1 1 * d.c 1 0)*(d.a 0 1 * d.b 0 1 * d.c 0 1 + d.a 1 1 * d.b 1 1 * d.c 1 1) - 2*(d.a 0 0 * d.b 0 0 * d.c 0 0 + d.a 1 0 * d.b 1 0 * d.c 1 0)*(d.a 0 0 * d.b 0 1 * d.c 0 0 + d.a 1 0 * d.b 1 1 * d.c 1 0)*(d.a 0 1 * d.b 0 0 * d.c 0 1 + d.a 1 1 * d.b 1 0 * d.c 1 1)*(d.a 0 1 * d.b 0 1 * d.c 0 1 + d.a 1 1 * d.b 1 1 * d.c 1 1) - 2*(d.a 0 0 * d.b 0 0 * d.c 0 0 + d.a 1 0 * d.b 1 0 * d.c 1 0)*(d.a 0 0 * d.b 0 1 * d.c 0 1 + d.a 1 0 * d.b 1 1 * d.c 1 1)*(d.a 0 1 * d.b 0 0 * d.c 0 0 + d.a 1 1 * d.b 1 0 * d.c 1 0)*(d.a 0 1 * d.b 0 1 * d.c 0 1 + d.a 1 1 * d.b 1 1 * d.c 1 1) + 4*(d.a 0 0 * d.b 0 0 * d.c 0 0 + d.a 1 0 * d.b 1 0 * d.c 1 0)*(d.a 0 0 * d.b 0 1 * d.c 0 1 + d.a 1 0 * d.b 1 1 * d.c 1 1)*(d.a 0 1 * d.b 0 0 * d.c 0 1 + d.a 1 1 * d.b 1 0 * d.c 1 1)*(d.a 0 1 * d.b 0 1 * d.c 0 0 + d.a 1 1 * d.b 1 1 * d.c 1 0) + (d.a 0 0 * d.b 0 0 * d.c 0 1 + d.a 1 0 * d.b 1 0 * d.c 1 1)^2*(d.a 0 1 * d.b 0 1 * d.c 0 0 + d.a 1 1 * d.b 1 1 * d.c 1 0)^2 + 4*(d.a 0 0 * d.b 0 0 * d.c 0 1 + d.a 1 0 * d.b 1 0 * d.c 1 1)*(d.a 0 0 * d.b 0 1 * d.c 0 0 + d.a 1 0 * d.b 1 1 * d.c 1 0)*(d.a 0 1 * d.b 0 0 * d.c 0 0 + d.a 1 1 * d.b 1 0 * d.c 1 0)*(d.a 0 1 * d.b 0 1 * d.c 0 1 + d.a 1 1 * d.b 1 1 * d.c 1 1) - 2*(d.a 0 0 * d.b 0 0 * d.c 0 1 + d.a 1 0 * d.b 1 0 * d.c 1 1)*(d.a 0 0 * d.b 0 1 * d.c 0 0 + d.a 1 0 * d.b 1 1 * d.c 1 0)*(d.a 0 1 * d.b 0 0 * d.c 0 1 + d.a 1 1 * d.b 1 0 * d.c 1 1)*(d.a 0 1 * d.b 0 1 * d.c 0 0 + d.a 1 1 * d.b 1 1 * d.c 1 0) - 2*(d.a 0 0 * d.b 0 0 * d.c 0 1 + d.a 1 0 * d.b 1 0 * d.c 1 1)*(d.a 0 0 * d.b 0 1 * d.c 0 1 + d.a 1 0 * d.b 1 1 * d.c 1 1)*(d.a 0 1 * d.b 0 0 * d.c 0 0 + d.a 1 1 * d.b 1 0 * d.c 1 0)*(d.a 0 1 * d.b 0 1 * d.c 0 0 + d.a 1 1 * d.b 1 1 * d.c 1 0) + (d.a 0 0 * d.b 0 1 * d.c 0 0 + d.a 1 0 * d.b 1 1 * d.c 1 0)^2*(d.a 0 1 * d.b 0 0 * d.c 0 1 + d.a 1 1 * d.b 1 0 * d.c 1 1)^2 - 2*(d.a 0 0 * d.b 0 1 * d.c 0 0 + d.a 1 0 * d.b 1 1 * d.c 1 0)*(d.a 0 0 * d.b 0 1 * d.c 0 1 + d.a 1 0 * d.b 1 1 * d.c 1 1)*(d.a 0 1 * d.b 0 0 * d.c 0 0 + d.a 1 1 * d.b 1 0 * d.c 1 0)*(d.a 0 1 * d.b 0 0 * d.c 0 1 + d.a 1 1 * d.b 1 0 * d.c 1 1) + (d.a 0 0 * d.b 0 1 * d.c 0 1 + d.a 1 0 * d.b 1 1 * d.c 1 1)^2*(d.a 0 1 * d.b 0 0 * d.c 0 0 + d.a 1 1 * d.b 1 0 * d.c 1 0)^2 := by ring
  rw [hD] at hkey
  have h3 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hkey
  have hma : (d.a 0 0 * d.b 0 0 * d.c 0 0 + d.a 1 0 * d.b 1 0 * d.c 1 0)*(d.a 0 1 * d.b 0 0 * d.c 0 1 + d.a 1 1 * d.b 1 0 * d.c 1 1) - (d.a 0 0 * d.b 0 0 * d.c 0 1 + d.a 1 0 * d.b 1 0 * d.c 1 1)*(d.a 0 1 * d.b 0 0 * d.c 0 0 + d.a 1 1 * d.b 1 0 * d.c 1 0) = ((d.a 0 0)*(d.a 1 1) - (d.a 0 1)*(d.a 1 0)) * ((d.b 0 0)*(d.b 1 0)*(d.c 0 0)*(d.c 1 1) - (d.b 0 0)*(d.b 1 0)*(d.c 0 1)*(d.c 1 0)) := by ring
  have hmb : (d.a 0 0 * d.b 0 0 * d.c 0 0 + d.a 1 0 * d.b 1 0 * d.c 1 0)*(d.a 0 0 * d.b 0 1 * d.c 0 1 + d.a 1 0 * d.b 1 1 * d.c 1 1) - (d.a 0 0 * d.b 0 0 * d.c 0 1 + d.a 1 0 * d.b 1 0 * d.c 1 1)*(d.a 0 0 * d.b 0 1 * d.c 0 0 + d.a 1 0 * d.b 1 1 * d.c 1 0) = ((d.b 0 0)*(d.b 1 1) - (d.b 0 1)*(d.b 1 0)) * ((d.a 0 0)*(d.a 1 0)*(d.c 0 0)*(d.c 1 1) - (d.a 0 0)*(d.a 1 0)*(d.c 0 1)*(d.c 1 0)) := by ring
  have hmc : (d.a 0 0 * d.b 0 0 * d.c 0 0 + d.a 1 0 * d.b 1 0 * d.c 1 0)*(d.a 0 0 * d.b 0 1 * d.c 0 1 + d.a 1 0 * d.b 1 1 * d.c 1 1) - (d.a 0 0 * d.b 0 1 * d.c 0 0 + d.a 1 0 * d.b 1 1 * d.c 1 0)*(d.a 0 0 * d.b 0 0 * d.c 0 1 + d.a 1 0 * d.b 1 0 * d.c 1 1) = ((d.c 0 0)*(d.c 1 1) - (d.c 0 1)*(d.c 1 0)) * ((d.a 0 0)*(d.a 1 0)*(d.b 0 0)*(d.b 1 1) - (d.a 0 0)*(d.a 1 0)*(d.b 0 1)*(d.b 1 0)) := by ring
  rw [← e000, ← e101, ← e001, ← e100] at hma
  rw [← e000, ← e011, ← e001, ← e010] at hmb
  rw [← e000, ← e011, ← e010, ← e001] at hmc
  norm_num at hma hmb hmc
  rcases mul_eq_zero.mp h3 with h12 | hc
  · rcases mul_eq_zero.mp h12 with ha | hb
    · rw [ha, zero_mul] at hma
      norm_num at hma
    · rw [hb, zero_mul] at hmb
      norm_num at hmb
  · rw [hc, zero_mul] at hmc
    norm_num at hmc

theorem main  :
    OpenTanuki.bilinearRank (Catalogue.nullFiliformZinbielMultiplication 3 ℂ) = 3 := by
  have e : OpenTanuki.bilinearRank (Catalogue.nullFiliformZinbielMultiplication 3 ℂ) =
      tensorRank (NullFiliformZinbielAlgebras.tensor 3 ℂ) := algebraRank_structAlg _
  rw [e]
  refine le_antisymm ?_ ?_
  · exact tensorRank_le
      { a := ![![1, 0, 0], ![1, 0, 0], ![0, 1, 0]]
        b := ![![1, 0, 0], ![0, 1, 0], ![1, 0, 0]]
        c := ![![0, 1, 0], ![0, 0, 1], ![0, 0, 2]]
        coefficients := by
          intro i j o
          fin_cases i <;> fin_cases j <;> fin_cases o <;>
            simp [NullFiliformZinbielAlgebras.tensor, Fin.sum_univ_succ] }
  · rw [le_tensorRank_iff]
    intro r d
    by_contra hr
    exact no_two (by
      have hd := (restrict d).extend (2 - r)
      rwa [show r + (2 - r) = 2 by omega] at hd)

end NullFiliformZinbielAlgebras.R004844