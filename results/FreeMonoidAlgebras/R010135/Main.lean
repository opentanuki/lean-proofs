import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.CoordinateProducts

/-! Over every field, the homogeneous product of the free monoid algebra on `k` letters in degrees
`a` and `b` has tensor rank at least `k^(a+b)`. Every word of length `a + b` is the concatenation of
a unique word of length `a` and a unique word of length `b`, so the output basis vectors are values
of the map. -/

namespace FreeMonoidAlgebras.R010135

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, for `k ≥ 1`, the homogeneous product of the free monoid algebra on `k`
letters in degrees `a` and `b` has tensor rank at least `k ^ (a + b)`. -/
theorem main (k a b : ℕ) (hk : 0 < k) (F : Type*) [Field F] :
    k ^ (a + b) ≤ bilinearRank (freeMonoidAlgebraHomogeneousProduct k a b F) := by
  have hb : 0 < k ^ b := pow_pos hk b
  refine le_bilinearRank_tensorBilin_third _ (fun c =>
    (⟨c / k ^ b, by rw [Nat.div_lt_iff_lt_mul hb, ← pow_add]; exact c.isLt⟩,
      ⟨c % k ^ b, Nat.mod_lt _ hb⟩)) (fun _ => 0) (fun c => ?_) (fun c c' hne hz => ?_)
  · simp [Nat.div_add_mod']
  · exfalso
    simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hz
    exact hne (Fin.ext (hz.trans (Nat.div_add_mod' _ _)))

end FreeMonoidAlgebras.R010135
