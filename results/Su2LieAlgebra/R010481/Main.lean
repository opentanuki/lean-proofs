import Catalogue.So3LieAlgebra
import Catalogue.Su2LieAlgebra
import Catalogue.Quaternions
import Catalogue.RankHelpers.FiniteInstances
import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.StructureConstants
import OpenTanuki.Border.Transform

/-! Over every field of characteristic zero the Levi-Civita symbol, the structure tensor of the
bracket of `so(3)` and of `su(2)` and the coordinate tensor of the cross product of pure
quaternions, has tensor rank and border rank five. The signed change of basis `L_1 = -A₂₃`,
`L_2 = A₁₃`, `L_3 = -A₁₂` carries the bracket of `𝔰𝔬₃` in the basis `A₁₂, A₁₃, A₂₃` to it; in that
basis five products of sums and differences of coordinates compute twice the bracket, and the
degree-one Koszul flattening has rank nine. -/

namespace Su2LieAlgebra.R010481
open OpenTanuki Catalogue SparseDecomposition

/-- The structure constants of the bracket of `𝔰𝔬₃` in the basis `A₁₂, A₁₃, A₂₃`. -/
def c : Fin 3 → Fin 3 → Fin 3 → ℤ :=
  ![![![0, 0, 0], ![0, 0, -1], ![0, 1, 0]], ![![0, 0, 1], ![0, 0, 0], ![-1, 0, 0]],
    ![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]]]

/-- Five terms of a decomposition of twice the tensor. -/
def terms : List (Term 3 3 3 ℤ) := [
  ⟨[(0, 1), (1, -1)], [(0, 1), (1, 1)], [(0, -1), (2, -1)]⟩,
  ⟨[(0, 1), (1, 1)], [(0, 1), (1, -1)], [(0, -1), (2, 1)]⟩,
  ⟨[(0, 1), (2, -1)], [(0, 1), (2, 1)], [(0, 1), (1, 1)]⟩,
  ⟨[(0, 1), (2, 1)], [(0, 1), (2, -1)], [(0, 1), (1, -1)]⟩,
  ⟨[(1, 1), (2, -1)], [(1, 1), (2, 1)], [(0, -2)]⟩]

/-- The sparse checker accepts the terms. -/
theorem checked : check terms
    (StructuredMatMul.denseSlices fun i j o =>
      2 * Tensor.structureConstants (R := ℤ) c i j o) = true := by
  decide +kernel

/-- Over every commutative ring in which `2` is a unit, the tensor rank is at most five. -/
theorem rank_le (S : Type*) [CommRing S] (hD : IsUnit (2 : S)) :
    tensorRank (Tensor.structureConstants (R := S) c) ≤ 5 :=
  Tensor.tensorRank_structureConstants_le_of_check c 2 terms checked S (by exact_mod_cast hD)

/-- Over every field of characteristic zero, the border rank is at least five. -/
theorem le_borderRank (F : Type) [Field F] [CharZero F] :
    5 ≤ borderRank (Tensor.structureConstants (R := F) c) := by
  have h := Tensor.le_borderRank_structureConstants (F := F) c NaturalFlattening.koszulFirst
    ![(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]
    ![((0, 1), 0), ((0, 1), 1), ((0, 1), 2), ((0, 2), 0), ((0, 2), 1), ((0, 2), 2), ((1, 2), 0),
      ((1, 2), 1), ((1, 2), 2)]
    !![0, 0, -2, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, -2, 0, 0, 0; 1, 0, 0, 0, 1, 0, 0, 0, -1;
      0, 2, 0, 0, 0, 0, 0, 0, 0; -1, 0, 0, 0, 1, 0, 0, 0, -1; 0, 0, 0, 0, 0, 0, 0, 2, 0;
      -1, 0, 0, 0, 1, 0, 0, 0, 1; 0, 0, 0, -2, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, -2, 0, 0]
    2 (by decide +kernel) (by norm_num)
  omega

/-- The signed permutation matrix of the change of basis `L_1 = -A₂₃`, `L_2 = A₁₃`,
`L_3 = -A₁₂`. -/
def change (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 3) R :=
  !![0, 0, -1; 0, 1, 0; -1, 0, 0]

/-- The change of basis is its own inverse. -/
theorem change_mul_change (R : Type*) [CommRing R] : change R * change R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [change, Matrix.mul_apply, Fin.sum_univ_three]

/-- The change of basis carries the bracket in the basis `A₁₂, A₁₃, A₂₃` to the Levi-Civita
symbol. -/
theorem tensor_eq (R : Type*) [CommRing R] :
    So3LieAlgebra.tensor R = (Tensor.structureConstants (R := R) c).transform
      (change R) (change R) (change R) := by
  funext a b o
  fin_cases a <;> fin_cases b <;> fin_cases o <;>
    simp [So3LieAlgebra.tensor, change, Tensor.transform_apply, Tensor.structureConstants, c,
      Fin.sum_univ_three]

/-- Over every field of characteristic zero, the Levi-Civita symbol has tensor rank five. -/
theorem tensorRank_eq (F : Type) [Field F] [CharZero F] :
    tensorRank (So3LieAlgebra.tensor F) = 5 := by
  rw [tensor_eq, tensorRank_transform_eq _ _ _ _ (change F) (change F) (change F)
    (change_mul_change F) (change_mul_change F) (change_mul_change F)]
  exact le_antisymm (rank_le F (isUnit_iff_ne_zero.mpr two_ne_zero))
    ((le_borderRank F).trans (borderRank_le_tensorRank _))

/-- Over every field of characteristic zero, the Levi-Civita symbol has border rank five. -/
theorem borderRank_eq (F : Type) [Field F] [CharZero F] :
    borderRank (So3LieAlgebra.tensor F) = 5 := by
  have back : (So3LieAlgebra.tensor F).transform (change F) (change F) (change F) =
      Tensor.structureConstants (R := F) c := by
    rw [tensor_eq, Tensor.transform_transform, change_mul_change, Tensor.transform_one]
  apply le_antisymm
  · rw [tensor_eq]
    exact (borderRank_transform_le _ _ _ _).trans ((borderRank_le_tensorRank _).trans
      (rank_le F (isUnit_iff_ne_zero.mpr two_ne_zero)))
  · calc 5 ≤ borderRank (Tensor.structureConstants (R := F) c) := le_borderRank F
      _ = borderRank ((So3LieAlgebra.tensor F).transform (change F) (change F) (change F)) := by
          rw [back]
      _ ≤ borderRank (So3LieAlgebra.tensor F) := borderRank_transform_le _ _ _ _

theorem main  :
    OpenTanuki.bilinearBorderRank (Catalogue.su2LieBracket ℝ) = 5 := by
  change bilinearBorderRank (LinearMap.mul ℝ (StructAlg ℝ (So3LieAlgebra.tensor ℝ))) = 5
  rw [OpenTanuki.Phase1.bilinearBorderRank_structAlg]
  exact borderRank_eq ℝ

end Su2LieAlgebra.R010481