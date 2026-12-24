import Catalogue.GeneralLinearGroupsOverFiniteFields
import Catalogue.SpecialLinearGroupsOverFiniteFields
import Catalogue.ProjectiveGeneralLinearGroups
import Catalogue.SymplecticGroupsOverFiniteFields
import Catalogue.OddDimensionalOrthogonalGroupsOverFiniteFields
import Catalogue.PlusTypeOrthogonalGroupsOverFiniteFields
import Catalogue.MinusTypeOrthogonalGroupsOverFiniteFields
import Catalogue.UnitaryGroupsOverFiniteFields
import Catalogue.UnitriangularGroupsOverFiniteFields
import Catalogue.BorelSubgroupsOverFiniteFields
import Catalogue.AffineGroupsOfTheLine
import Catalogue.FrobeniusGroupsOfOrderPd
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-! Checks of the definitions of the finite linear groups O000729 (GL), O000730 (SL), O000732 (PGL),
O000733 (Sp), O000734, O000735, O000736 (orthogonal groups), O000737 (unitary groups), O000713
(unitriangular groups), O000731 (Borel subgroups), O000715 and O000738 (affine groups), and O000716
(Frobenius groups of order pd), against values computed by hand from the records over small prime
fields: orders, membership of explicit matrices, and the orders of the orthogonal groups of degree
two, `|O^+_2(3)| = 4` and `|O^-_2(3)| = 8`. -/

namespace Catalogue.Tests.FiniteLinearGroups

open Catalogue Matrix OpenTanuki.AlgebraicGroups

/-- The group `GL_2(3)` has `48 = 3 · (3 - 1)(3^2 - 1)` elements. -/
example : Nat.card (GeneralLinearGroupsOverFiniteFields 2 (ZMod 3)) = 48 := by
  rw [Matrix.card_GL_field, ZMod.card]; decide

/-- The group `GL_3(2)` has `168` elements, the order of `PSL_2(7)`. -/
example : Nat.card (GeneralLinearGroupsOverFiniteFields 3 (ZMod 2)) = 168 := by
  rw [Matrix.card_GL_field, ZMod.card]; decide

/-- The matrix `x := [[0, 2], [1, 0]]` of determinant `1` lies in `SL_2(3)`, and it has order four
with `x^2 = -I`. -/
example :
    let x : SpecialLinearGroupsOverFiniteFields 2 (ZMod 3) := ⟨!![0, 2; 1, 0], by decide⟩
    x ^ 2 = -1 ∧ x ^ 4 = 1 ∧ x ^ 2 ≠ 1 := by decide

/-- The scalar matrices are central, so their images in `PGL_2(3)` are trivial. -/
example : (QuotientGroup.mk (Units.map (Matrix.scalar (Fin 2) : ZMod 3 →+* _).toMonoidHom
    (Units.mk0 2 (by decide))) : ProjectiveGeneralLinearGroups 2 (ZMod 3)) = 1 := by
  rw [QuotientGroup.eq_one_iff, Subgroup.mem_center_iff]
  intro g
  ext i j
  simp [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]

/-- With `J = [[0, -1], [1, 0]]`, the matrix `[[1, 1], [0, 1]]` is symplectic over `ZMod 3`, while
`[[2, 0], [0, 1]]`, of determinant `2`, is not. -/
example : (fromBlocks !![1] !![1] !![0] !![1] : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) (ZMod 3)) ∈
      symplecticGroup (Fin 1) (ZMod 3) ∧
    (fromBlocks !![2] !![0] !![0] !![1] : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) (ZMod 3)) ∉
      symplecticGroup (Fin 1) (ZMod 3) := by
  simp only [SymplecticGroup.mem_iff]
  decide

/-- Over `ZMod 3`, exactly four `2 × 2` matrices preserve the plus-type form `x_1 y_1`, the order
`2(3 - 1)` of `O^+_2(3)`, and exactly eight preserve the minus-type form `z_1^2 + z_1 z_2 + 2 z_2^2`,
the order `2(3 + 1)` of `O^-_2(3)`. -/
example :
    (Finset.univ.filter fun A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) (ZMod 3) =>
      ∀ v, PlusTypeOrthogonalGroups.form 1 (ZMod 3) (A *ᵥ v) = PlusTypeOrthogonalGroups.form 1 (ZMod 3) v).card = 4 ∧
    (Finset.univ.filter fun A : Matrix ((Fin 0 ⊕ Fin 0) ⊕ Fin 2) ((Fin 0 ⊕ Fin 0) ⊕ Fin 2) (ZMod 3) =>
      ∀ v, MinusTypeOrthogonalGroups.form 1 (ZMod 3) 2 (A *ᵥ v) =
        MinusTypeOrthogonalGroups.form 1 (ZMod 3) 2 v).card = 8 := by
  decide +kernel

/-- Over `ZMod 3`, exactly the two matrices `±1` preserve the form `x_0^2` of `O_1(3)`. -/
example :
    (Finset.univ.filter fun A : Matrix (Unit ⊕ (Fin 0 ⊕ Fin 0)) (Unit ⊕ (Fin 0 ⊕ Fin 0)) (ZMod 3) =>
      ∀ v, OddDimensionalOrthogonalGroups.form 0 (ZMod 3) (A *ᵥ v) =
        OddDimensionalOrthogonalGroups.form 0 (ZMod 3) v).card = 2 := by
  decide +kernel

/-- For the identity in place of the conjugation, the unitary condition `(A.map σ)ᵀ A = 1` holds for
the rotation `[[0, 1], [4, 0]]` over `ZMod 5` and fails for `[[1, 1], [0, 1]]`. -/
example : ((!![0, 1; 4, 0] : Matrix (Fin 2) (Fin 2) (ZMod 5)).map (RingHom.id (ZMod 5)))ᵀ *
      !![0, 1; 4, 0] = 1 ∧
    ((!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 5)).map (RingHom.id (ZMod 5)))ᵀ * !![1, 1; 0, 1] ≠ 1 := by
  decide

/-- The upper unitriangular matrix `[[1, 1, 1], [0, 1, 1], [0, 0, 1]]` over `ZMod 2` lies in
`UT_3(2)`, and the upper triangular matrix `[[2, 1], [0, 1]]` over `ZMod 3` lies in `B_2(3)` but not
in `UT_2(3)`. -/
example :
    let u : GL (Fin 3) (ZMod 2) := ⟨!![1, 1, 1; 0, 1, 1; 0, 0, 1], !![1, 1, 0; 0, 1, 1; 0, 0, 1], by decide, by decide⟩
    let b : GL (Fin 2) (ZMod 3) := ⟨!![2, 1; 0, 1], !![2, 1; 0, 1], by decide, by decide⟩
    u ∈ (MatrixAlgGroup.unipotent (ZMod 2) 3).points (ZMod 2) ∧
      b ∈ (MatrixAlgGroup.borel (ZMod 3) 2).points (ZMod 3) ∧
      b ∉ (MatrixAlgGroup.unipotent (ZMod 3) 2).points (ZMod 3) := by
  intro u b
  refine ⟨(MatrixAlgGroup.mem_points_unipotent _ _ _).mpr ⟨?_, by decide⟩,
    (MatrixAlgGroup.mem_points_borel _ _ _).mpr ?_, fun h => ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> revert hij <;> decide
  · intro i j hij; fin_cases i <;> fin_cases j <;> revert hij <;> decide
  · have := ((MatrixAlgGroup.mem_points_unipotent _ _ _).mp h).2 0
    revert this; decide

/-- The affine map `x ↦ 2x + 1` of `𝔽_3`, the matrix `[[2, 1], [0, 1]]`, lies in `AGL_1(3)`, and the
map `x ↦ 4x + 1` of `𝔽_5` lies in the Frobenius group `C_5 ⋊ C_2`, since `4^2 = 1`. -/
example :
    let a : GL (Fin 2) (ZMod 3) := ⟨!![2, 1; 0, 1], !![2, 1; 0, 1], by decide, by decide⟩
    let f : GL (Fin 2) (ZMod 5) := ⟨!![4, 1; 0, 1], !![4, 1; 0, 1], by decide, by decide⟩
    a ∈ (MatrixAlgGroup.generalLinear (ZMod 3) 1).affine.points (ZMod 3) ∧
      f ∈ MatrixAlgGroup.affineSubgroup (FrobeniusGroupsOfOrderPd.rootsMatrices 5 2) := by
  intro a f
  constructor
  · rw [MatrixAlgGroup.points_affine]
    refine ⟨⟨!![2], !![2], by decide, by decide⟩, by simp [MatrixAlgGroup.points_generalLinear], ![1], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  · refine ⟨⟨!![4], !![4], by decide, by decide⟩, ⟨⟨4, 4, by decide, by decide⟩, ?_, ?_⟩, ![1], ?_⟩
    · rw [SetLike.mem_coe, mem_rootsOfUnity]; ext; decide
    · ext i j; fin_cases i; fin_cases j; rfl
    · ext i j; fin_cases i <;> fin_cases j <;> rfl

end Catalogue.Tests.FiniteLinearGroups
