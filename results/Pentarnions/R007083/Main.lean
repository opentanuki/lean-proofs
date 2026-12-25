import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.Pentarnions

/-! Over every commutative ring with the strong rank condition, the pentarnion commutator `(x, y) ↦
x y - y x` has tensor rank at most `12`, the number of ordered pairs of distinct imaginary units,
which are exactly the pairs of basis elements that do not commute. -/

namespace Pentarnions.R007083

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- The structure constants of the pentarnions over the integers, as a table. -/
def table : Tensor 5 5 5 ℤ :=
  ![![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]],
    ![![0, 1, 0, 0, 0], ![-2, 0, 0, 0, 0], ![0, 0, 0, 1, 1], ![0, 0, -1, 0, -1], ![0, 0, -1, -1, 0]],
    ![![0, 0, 1, 0, 0], ![0, 0, 0, -1, -1], ![-2, 0, 0, 0, 0], ![0, 1, 0, 0, 1], ![0, -1, 0, -1, 0]],
    ![![0, 0, 0, 1, 0], ![0, 0, 1, 0, 1], ![0, -1, 0, 0, -1], ![-2, 0, 0, 0, 0], ![0, -1, -1, 0, 0]],
    ![![0, 0, 0, 0, 1], ![0, 0, 1, 1, 0], ![0, 1, 0, 1, 0], ![0, 1, 1, 0, 0], ![-2, 0, 0, 0, 0]]]

set_option maxHeartbeats 4000000 in
/-- Over every commutative ring, the structure constants of the pentarnions are the images of the
integer table. -/
theorem tensor_cast (R : Type*) [CommRing R] (a b c : Fin 5) :
    Pentarnions.tensor R a b c = (table a b c : R) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [Pentarnions.tensor, Hypercomplex.tensorOfBilin, Pentarnions.product, table]

/-- Over every commutative ring `R` with the strong rank condition, the pentarnion commutator has
tensor rank at most `12`, the number of pairs of basis elements that do not commute. -/
theorem main (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (pentarnionCommutator R) ≤ 12 := by
  have h := tensorRank_le_card_int_support
    (fun i j k => Pentarnions.tensor R i j k - Pentarnions.tensor R j i k)
    (fun i j k => table i j k - table j i k)
    (fun a b c hz => by rw [commutator_cast (tensor_cast R) a b c, hz, Int.cast_zero])
  exact le_of_eq_of_le (bilinearRank_structAlg_commutator (Pentarnions.tensor R))
    (h.trans_eq (by decide : _ = 12))

end Pentarnions.R007083
