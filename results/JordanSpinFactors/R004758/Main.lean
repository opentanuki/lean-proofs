import Catalogue.JordanSpinFactors
import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Catalogue.KoszulCertificate
import Mathlib.Analysis.Complex.Basic

/-! Over the real numbers, the product of the spin factor `J(ℝ²)` has border rank `4`. With the idempotents
`e_± = (1 ± e_1)/2`, the four products `(x_0 ± x_1 ± x_2)(y_0 ± y_1 ± y_2)` give all coordinates of the product
with coefficients in `1/4 ℤ`. A Koszul flattening has a `7 × 7` submatrix whose integer inverse has the scale
`-1`, so the border rank is at least `4`; border rank is at most tensor rank. -/

namespace JordanSpinFactors.R004758
open OpenTanuki OpenTanuki.Phase1 Catalogue

/-- The linear forms `x_0 ± x_1 ± x_2`. -/
def formZ : Fin 4 → Fin (2 + 1) → ℤ := ![![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![1, -1, -1]]

/-- Four times the output factors. -/
def outZ : Fin 4 → Fin (2 + 1) → ℤ := ![![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![1, -1, -1]]

theorem decomp : ∀ a b o, 4 * Tensor.spinFactor ℤ 2 a b o = ∑ t, formZ t a * formZ t b * outZ t o := by
  decide +kernel

/-- The rows of the Koszul minor. -/
def rowsZ : Fin 7 → Fin 3 × Fin (2 + 1) := ![(2, 1), (1, 2), (0, 1), (1, 0), (1, 1), (0, 2), (0, 0)]

/-- The columns of the Koszul minor. -/
def colsZ : Fin 7 → (Fin 3 × Fin 3) × Fin (2 + 1) := ![((0, 1), 2), ((0, 1), 0), ((0, 2), 0), ((1, 2), 2), ((1, 2), 0), ((0, 1), 1), ((0, 2), 2)]

/-- The inverse of the Koszul minor up to the scale `-1`. -/
def invZ : Fin 7 → Fin 7 → ℤ := ![![1, 1, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0], ![0, 0, -1, -1, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, -1, 0, -1]]

theorem koszul : ∀ x y, ∑ z, koszulRestrictedEntry (Tensor.spinFactor ℤ 2) ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
    (rowsZ x) (colsZ z) * invZ z y = if x = y then (-1 : ℤ) else 0 := by
  decide +kernel

theorem main  :
    OpenTanuki.bilinearBorderRank (Catalogue.jordanSpinFactorProduct 2 ℝ) = 4 := by
  refine (OpenTanuki.Phase1.bilinearBorderRank_structAlg _).trans ?_
  have hT : Tensor.spinFactor ℝ 2 = fun a b o => ((Tensor.spinFactor ℤ 2 a b o : ℤ) : ℝ) := by
    funext a b o
    exact Tensor.spinFactor_eq_cast ℝ 2 a b o
  rw [hT]
  have hup : tensorRank (fun a b o => ((Tensor.spinFactor ℤ 2 a b o : ℤ) : ℝ)) ≤ 4 := tensorRank_le
    { a := fun t i => (formZ t i : ℝ)
      b := fun t j => (formZ t j : ℝ)
      c := fun t o => (outZ t o : ℝ) / 4
      coefficients := fun i j o => by
        have h := congrArg (fun z : ℤ => (z : ℝ)) (decomp i j o)
        push_cast at h
        rw [show (∑ t, (formZ t i : ℝ) * (formZ t j : ℝ) * ((outZ t o : ℝ) / 4)) =
            (∑ t, (formZ t i : ℝ) * (formZ t j : ℝ) * (outZ t o : ℝ)) / 4 by
          rw [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          ring, ← h]
        ring }
  have hlow := le_borderRank_of_int_koszul ℝ (Tensor.spinFactor ℤ 2) ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
    rowsZ colsZ invZ (-1) koszul (by norm_num)
  have hb := borderRank_le_tensorRank (fun a b o => ((Tensor.spinFactor ℤ 2 a b o : ℤ) : ℝ))
  change 7 ≤ 2 * _ at hlow
  omega

end JordanSpinFactors.R004758