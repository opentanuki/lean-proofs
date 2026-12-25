import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.Pentarnions
import OpenTanuki.Border.Flattening

/-! Over every field in which `2 ≠ 0`, the pentarnion commutator `(x, y) ↦ x y - y x` has tensor
rank at least `4`: the commutators with the four imaginary units `I, J, K, L` are linearly
independent. The square submatrix of the first flattening at the rows `I, J, K, L` and the columns
`(I, J)`, `(I, K)`, `(I, L)`, `(J, K)` has an integer matrix `B` with product `32` times the
identity, which `decide` checks, and `32 = 2^5` is nonzero in the field. -/

namespace Pentarnions.R007082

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

/-- Over every field `F` in which `2 ≠ 0`, the pentarnion commutator has tensor rank at least `4`:
the commutators with the four imaginary units are linearly independent, which a square submatrix of
the first flattening with an integer inverse up to the factor `32` certifies. -/
theorem main (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) : 4 ≤ bilinearRank (pentarnionCommutator F) := by
  have hT : (fun i j k => Pentarnions.tensor F i j k - Pentarnions.tensor F j i k :
      Tensor 5 5 5 F) = fun i j k => ((table i j k - table j i k : ℤ) : F) := by
    funext i j k
    exact commutator_cast (tensor_cast F) i j k
  have h32 : ((32 : ℤ) : F) ≠ 0 := by
    rw [show ((32 : ℤ) : F) = 2 ^ 5 by norm_num]
    exact pow_ne_zero _ h2
  have h := NaturalFlattening.flatFirst.le_borderRank_of_int_mul_eq_smul_one (F := F)
    (fun i j k => table i j k - table j i k) ![1, 2, 3, 4] ![(1, 2), (1, 3), (1, 4), (2, 3)]
    !![-8, 8, 8, 8; -8, -8, -8, 8; 8, -8, 8, -8; 16, 0, 0, 0] (by decide) h32
  rw [one_mul, ← hT] at h
  exact (h.trans (borderRank_le_tensorRank _)).trans_eq
    (bilinearRank_structAlg_commutator (Pentarnions.tensor F)).symm

end Pentarnions.R007082
