import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.LinearCrossCorrelation

/-! Over every field, the linear cross-correlation of sequences of lengths `m` and `n` has tensor
rank at least `m + n - 1`: the correlation at every lag `l` has a term `x_i y_{i+l}` that occurs at
no other lag, so the values span the output. -/

namespace LinearCrossCorrelation.R010150

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, for positive `m` and `n`, the linear cross-correlation of sequences of
lengths `m` and `n` has tensor rank at least `m + n - 1`. -/
theorem main (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (F : Type*) [Field F] :
    m + n - 1 ≤ bilinearRank (linearCrossCorrelation m n F) := by
  refine le_bilinearRank_tensorBilin_third _ (fun o =>
    (⟨m - 1 - min (o : ℕ) (m - 1), by omega⟩, ⟨o - min (o : ℕ) (m - 1), by have := o.isLt; omega⟩))
    (fun _ => 0) (fun o => ?_) (fun o o' hne hz => ?_)
  · simp only [linearCrossCorrelationTensor]
    rw [ite_eq_left (by omega)]
    exact one_ne_zero
  · exfalso
    simp only [linearCrossCorrelationTensor, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at hz
    exact hne (Fin.ext (by omega))

end LinearCrossCorrelation.R010150
