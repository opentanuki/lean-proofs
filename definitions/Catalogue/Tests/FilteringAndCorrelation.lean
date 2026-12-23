import Catalogue.Maps.LinearCrossCorrelation
import Catalogue.Maps.FiniteImpulseResponseFiltering
import Catalogue.Maps.TwoDimensionalFiniteImpulseResponseFiltering

/-! Checks of the definitions of M001275, M001276, and M001277 against the records, with values
computed outside Lean from the records' formulas: cross-correlations for `(m, n) = (2, 3)` and
`(3, 2)`, filterings `F(2, 3)` and `F(4, 2)` together with the record's formula
`y_i = ∑ k, d_{i+k} g_k` for all sizes, and two-dimensional filterings for
`(m, n, r, s) = (2, 3, 2, 2)` and `(3, 3, 2, 3)`. -/

namespace Catalogue.Tests.FilteringAndCorrelation

open Catalogue OpenTanuki

/-- The correlation of `(1, 2)` with `(3, 4, 5)` at the lags `-1, 0, 1, 2` is `(6, 11, 14, 5)`. -/
example : linearCrossCorrelation 2 3 ℤ ![1, 2] ![3, 4, 5] = ![6, 11, 14, 5] := by
  decide

/-- The correlation of `(1, 2, 3)` with `(4, 5)` at the lags `-2, -1, 0, 1` is `(12, 23, 14, 5)`. -/
example : linearCrossCorrelation 3 2 ℤ ![1, 2, 3] ![4, 5] = ![12, 23, 14, 5] := by
  decide

/-- Filtering is `y_i = ∑ k, d_{i+k} g_k`. -/
example (m r : ℕ) (R : Type*) [CommRing R] (g : Fin r → R) (d : Fin (m + r - 1) → R) (i : Fin m) :
    finiteImpulseResponseFiltering m r R g d i =
      ∑ k : Fin r, d ⟨i + k, by have := i.isLt; have := k.isLt; omega⟩ * g k := by
  simp only [finiteImpulseResponseFiltering, tensorBilin_apply, Tensor.eval,
    finiteImpulseResponseFilteringTensor, ite_mul, one_mul, zero_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single ⟨i + k, by have := i.isLt; have := k.isLt; omega⟩]
  · simp [mul_comm]
  · intro e _ he
    simp only [ite_eq_right_iff]
    exact fun h => absurd (Fin.ext h) he
  · simp

/-- `F(2, 3)` with the taps `(1, 2, 3)` and the samples `(4, 5, 6, 7)` gives `(32, 38)`. -/
example : finiteImpulseResponseFiltering 2 3 ℤ ![1, 2, 3] ![4, 5, 6, 7] = ![32, 38] := by
  decide

/-- `F(4, 2)` with the taps `(2, -1)` and the samples `(1, 3, 5, 7, 9)` gives `(-1, 1, 3, 5)`. -/
example : finiteImpulseResponseFiltering 4 2 ℤ ![2, -1] ![1, 3, 5, 7, 9] = ![-1, 1, 3, 5] := by
  decide

/-- The `2 × 2` filter `(1 2; 3 4)` on the `3 × 4` tile with the entries `1, …, 12` in row-major
order gives the `2 × 3` outputs `(44 54 64; 84 94 104)`. -/
example : twoDimensionalFiniteImpulseResponseFiltering 2 3 2 2 ℤ ![1, 2, 3, 4]
    ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] = ![44, 54, 64, 84, 94, 104] := by
  decide

/-- The `2 × 3` filter `(1 -1 2; 0 3 -2)` on the `4 × 5` tile with the entries `1, …, 20` gives
the `3 × 3` outputs `(10 13 16; 25 28 31; 40 43 46)`. -/
example : twoDimensionalFiniteImpulseResponseFiltering 3 3 2 3 ℤ ![1, -1, 2, 0, 3, -2]
    ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] =
      ![10, 13, 16, 25, 28, 31, 40, 43, 46] := by
  decide

end Catalogue.Tests.FilteringAndCorrelation
