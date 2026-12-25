import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.FiniteImpulseResponseFiltering

/-! Over every field, finite impulse response filtering with `r` taps and `m` outputs has tensor
rank at least `m + r - 1`. Every sample `d_e` meets some tap `g_k` in some output `y_i` with
`e = i + k`, and no other sample meets `g_k` in `y_i`, so the second flattening is injective. -/

namespace FiniteImpulseResponseFiltering.R010152

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, for positive `m` and `r`, finite impulse response filtering `F(m, r)` has
tensor rank at least `m + r - 1`. -/
theorem main (m r : ℕ) (hm : 0 < m) (hr : 0 < r) (F : Type*) [Field F] :
    m + r - 1 ≤ bilinearRank (finiteImpulseResponseFiltering m r F) := by
  refine le_bilinearRank_tensorBilin_second _ (fun e =>
    (⟨min (e : ℕ) (r - 1), by omega⟩, ⟨e - min (e : ℕ) (r - 1), by have := e.isLt; omega⟩)) (fun _ => 0)
    (fun e => ?_) (fun e e' hne hz => ?_)
  · simp only [finiteImpulseResponseFilteringTensor]
    rw [ite_eq_left (by omega)]
    exact one_ne_zero
  · exfalso
    simp only [finiteImpulseResponseFilteringTensor, ne_eq, ite_eq_right_iff, one_ne_zero,
      imp_false, not_not] at hz
    exact hne (Fin.ext (by omega))

end FiniteImpulseResponseFiltering.R010152
