import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.Trionions

/-! Over every field in which `2 ≠ 0`, the trionion commutator `(x, y) ↦ x y - y x` has tensor rank
at least `2`: the commutators `[U, V] = -4 U` and `[V, U] = 4 U` make the commutators with `U` and
`V` linearly independent. -/

namespace Trionions.R007080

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

/-- Over every field `F` in which `2 ≠ 0`, the trionion commutator has tensor rank at least `2`: the
commutators `[U, V] = -4 U` and `[V, U] = 4 U` make the commutators with `U` and `V` linearly
independent. -/
theorem main (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) : 2 ≤ bilinearRank (trionionCommutator F) := by
  have h4 : ((4 : ℤ) : F) ≠ 0 := by
    rw [show ((4 : ℤ) : F) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  have h := le_tensorRank_of_int_first_scaled
    (fun i j k => Trionions.tensor F i j k - Trionions.tensor F j i k)
    (fun i j k => table i j k - table j i k) (commutator_cast (tensor_cast F)) ![2, 1]
    ![(1, 1), (2, 1)] 4 h4 (by decide) (by decide)
  exact h.trans_eq (bilinearRank_structAlg_commutator (Trionions.tensor F)).symm

end Trionions.R007080
