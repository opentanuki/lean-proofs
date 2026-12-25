import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.Trionions

/-! Over every commutative ring with the strong rank condition, the trionion commutator `(x, y) ↦ x
y - y x` has tensor rank at most `2`: the only pairs of basis elements that do not commute are `(U,
V)` and `(V, U)`. -/

namespace Trionions.R007081

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- The structure constants of the trionions over the integers, as a table. -/
def table : Tensor 3 3 3 ℤ :=
  ![![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]],
    ![![0, 1, 0], ![-6, 0, 0], ![0, -2, 0]],
    ![![0, 0, 1], ![0, 2, 0], ![-2, 0, 0]]]

set_option maxHeartbeats 4000000 in
/-- Over every commutative ring, the structure constants of the trionions are the images of the
integer table. -/
theorem tensor_cast (R : Type*) [CommRing R] (a b c : Fin 3) :
    Trionions.tensor R a b c = (table a b c : R) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [Trionions.tensor, Hypercomplex.tensorOfBilin, Trionions.product, table]

/-- Over every commutative ring `R` with the strong rank condition, the trionion commutator has
tensor rank at most `2`: the only pairs of basis elements that do not commute are `(U, V)` and `(V,
U)`. -/
theorem main (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (trionionCommutator R) ≤ 2 := by
  have h := tensorRank_le_card_int_support
    (fun i j k => Trionions.tensor R i j k - Trionions.tensor R j i k)
    (fun i j k => table i j k - table j i k)
    (fun a b c hz => by rw [commutator_cast (tensor_cast R) a b c, hz, Int.cast_zero])
  exact le_of_eq_of_le (bilinearRank_structAlg_commutator (Trionions.tensor R))
    (h.trans_eq (by decide : _ = 2))

end Trionions.R007081
