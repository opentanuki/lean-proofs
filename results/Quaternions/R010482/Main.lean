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

namespace Quaternions.R010482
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

open Module

/-- Let `R` be a commutative ring, and let `f` and `f'` be bilinear maps with bases of their inputs
and outputs. If at all inputs with equal coordinates the values of `f` and `f'` have equal
coordinates, then `f` and `f'` have the same coordinate tensor. -/
theorem bilinearTensor_eq_of_coords {R : Type*} [CommRing R] {m n k : ℕ}
    {M N P M' N' P' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
    [AddCommGroup P'] [Module R P']
    (bM : Basis (Fin m) R M) (bN : Basis (Fin n) R N) (bP : Basis (Fin k) R P)
    (bM' : Basis (Fin m) R M') (bN' : Basis (Fin n) R N') (bP' : Basis (Fin k) R P')
    (f : M →ₗ[R] N →ₗ[R] P) (f' : M' →ₗ[R] N' →ₗ[R] P')
    (h : ∀ (x : Fin m → R) (y : Fin n → R) (o : Fin k),
      bP.repr (f (∑ i, x i • bM i) (∑ j, y j • bN j)) o =
        bP'.repr (f' (∑ i, x i • bM' i) (∑ j, y j • bN' j)) o) :
    bilinearTensor bM bN bP f = bilinearTensor bM' bN' bP' f' := by
  funext i j o
  have := h (Pi.single i 1) (Pi.single j 1) o
  simpa [bilinearTensor, Pi.single_apply, ite_smul] using this

/-- Let `R` be a commutative ring and `x, y ∈ R^3`. Then the bracket of `so(3)_R` at the elements
with coordinates `x` and `y` in the basis `L_1, L_2, L_3` has the coordinates of the cross product
of the pure quaternions with coordinates `x` and `y`. -/
theorem so3_coords (R : Type*) [CommRing R] (x y : Fin 3 → R) (k : Fin 3) :
    (So3LieAlgebra.basis R).repr
      (so3LieBracket R (∑ i, x i • So3LieAlgebra.basis R i)
        (∑ i, y i • So3LieAlgebra.basis R i)) k =
      pureQuaternionCrossProduct R x y k := by
  have hx : (∑ i, x i • So3LieAlgebra.basis R i : So3LieAlgebra R) = x :=
    (So3LieAlgebra.basis R).sum_repr x
  have hy : (∑ i, y i • So3LieAlgebra.basis R i : So3LieAlgebra R) = y :=
    (So3LieAlgebra.basis R).sum_repr y
  rw [hx, hy]
  show (∑ i, ∑ j, So3LieAlgebra.tensor R i j k * x i * y j) = _
  fin_cases k <;>
    simp [So3LieAlgebra.tensor, Fin.sum_univ_three, pureQuaternionCrossProduct, Quaternions.ofPure,
      Quaternions.imPart]
  all_goals ring

/-- Let `R` be a commutative ring and `x, y ∈ R^3`. Then the coordinates of the cross product of the
pure quaternions with coordinates `x` and `y` in the standard basis of `R^3` are its entries. -/
theorem cross_coords (R : Type*) [CommRing R] (x y : Fin 3 → R) (k : Fin 3) :
    (Pi.basisFun R (Fin 3)).repr (pureQuaternionCrossProduct R
      (∑ i, x i • Pi.basisFun R (Fin 3) i) (∑ i, y i • Pi.basisFun R (Fin 3) i)) k =
      pureQuaternionCrossProduct R x y k := by
  have hx : (∑ i, x i • Pi.basisFun R (Fin 3) i) = x := by
    simpa using (Pi.basisFun R (Fin 3)).sum_repr x
  have hy : (∑ i, y i • Pi.basisFun R (Fin 3) i) = y := by
    simpa using (Pi.basisFun R (Fin 3)).sum_repr y
  rw [hx, hy, Pi.basisFun_repr]

/-- Let `R` be a commutative ring. Then the coordinate tensor of the bracket of `so(3)_R` in the
basis `L_1, L_2, L_3` is that of the cross product in the standard basis of `R^3`. -/
theorem so3_tensor (R : Type*) [CommRing R] :
    bilinearTensor (So3LieAlgebra.basis R) (So3LieAlgebra.basis R) (So3LieAlgebra.basis R)
        (so3LieBracket R) =
      bilinearTensor (Pi.basisFun R (Fin 3)) (Pi.basisFun R (Fin 3)) (Pi.basisFun R (Fin 3))
        (pureQuaternionCrossProduct R) :=
  bilinearTensor_eq_of_coords _ _ _ _ _ _ _ _ fun x y k =>
    (so3_coords R x y k).trans (cross_coords R x y k).symm

theorem main (R : Type) [Field R] [CharZero R] :
    OpenTanuki.bilinearBorderRank (Catalogue.pureQuaternionCrossProduct R) = 5 := by
  rw [bilinearBorderRank_eq (Pi.basisFun R (Fin 3)) (Pi.basisFun R (Fin 3))
    (Pi.basisFun R (Fin 3)), ← so3_tensor,
    show bilinearTensor (So3LieAlgebra.basis R) (So3LieAlgebra.basis R) (So3LieAlgebra.basis R)
      (so3LieBracket R) = So3LieAlgebra.tensor R from StructAlg.structureTensor_basis]
  exact borderRank_eq R

end Quaternions.R010482