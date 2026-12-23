import Catalogue.FaceSemigroupAlgebrasLineArrangements

/-! Checks of the face semigroup algebra definitions against the records O000293, M000543, M000885,
and M000886. The elements, their order, the products, and the other values below were computed
outside Lean from the records' text: for the lines through the origin at the angles `kπ/c` with the
positive side counterclockwise, the sign vectors of the origin, of the points at the angles `jπ/c`,
and of the points at the angles `(j + 1/2)π/c` were computed numerically from the signs of `⟨n_k,
p⟩` for the normals `n_k = (-sin(kπ/c), cos(kπ/c))`, and multiplied by the record's rule `(AB)_i =
A_i` if `A_i ≠ 0` and `B_i` otherwise; the Python model also checks that the products of faces are
faces. -/

namespace Catalogue.Tests.FaceSemigroupAlgebrasLineArrangements

open Catalogue OpenTanuki MvPolynomial Module

/-- The hypothesis `2 ≤ c` of the record. -/
theorem two_le (c : ℕ) (h : 2 ≤ c := by norm_num) : 2 ≤ c := h

/-! The number of elements is `4c + 1`. -/

example : (FaceSemigroupAlgebrasLineArrangements.faces 2).length = 9 := by decide

example : (FaceSemigroupAlgebrasLineArrangements.faces 3).length = 13 := by decide

example : (FaceSemigroupAlgebrasLineArrangements.faces 4).length = 17 := by decide

/-! The elements for `c` = 2, in the order of the basis. -/

example : (FaceSemigroupAlgebrasLineArrangements.faces 2) =
    [[0, 0], [0, -1], [1, 0], [0, 1], [-1, 0], [1, -1], [1, 1], [-1, 1], [-1, -1]] := by
  decide

/-! The elements for `c` = 3, in the order of the basis. -/

example : (FaceSemigroupAlgebrasLineArrangements.faces 3) =
    [[0, 0, 0], [0, -1, -1], [1, 0, -1], [1, 1, 0], [0, 1, 1], [-1, 0, 1], [-1, -1, 0], [1, -1, -1], [1, 1, -1], [1, 1, 1], [-1, 1, 1], [-1, -1, 1], [-1, -1, -1]] := by
  decide

/-! Products of basis elements for `c` = 3. -/

-- [1, 0, -1] * [1, 1, 1] = [1, 1, -1]
example (F : Type*) [Field F] :
    FaceSemigroupAlgebrasLineArrangements.basis 3 (two_le 3) F ⟨2, by decide⟩ * FaceSemigroupAlgebrasLineArrangements.basis 3 (two_le 3) F ⟨9, by decide⟩ =
      FaceSemigroupAlgebrasLineArrangements.basis 3 (two_le 3) F ⟨8, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [-1, -1, -1] * [-1, -1, -1] = [-1, -1, -1]
example (F : Type*) [Field F] :
    FaceSemigroupAlgebrasLineArrangements.basis 3 (two_le 3) F ⟨12, by decide⟩ * FaceSemigroupAlgebrasLineArrangements.basis 3 (two_le 3) F ⟨12, by decide⟩ =
      FaceSemigroupAlgebrasLineArrangements.basis 3 (two_le 3) F ⟨12, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [0, -1, -1] * [0, 1, 1] = [0, -1, -1]
example (F : Type*) [Field F] :
    FaceSemigroupAlgebrasLineArrangements.basis 3 (two_le 3) F ⟨1, by decide⟩ * FaceSemigroupAlgebrasLineArrangements.basis 3 (two_le 3) F ⟨4, by decide⟩ =
      FaceSemigroupAlgebrasLineArrangements.basis 3 (two_le 3) F ⟨1, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [0, -1, -1] * [1, -1, -1] = [1, -1, -1]
example (F : Type*) [Field F] :
    FaceSemigroupAlgebrasLineArrangements.basis 3 (two_le 3) F ⟨1, by decide⟩ * FaceSemigroupAlgebrasLineArrangements.basis 3 (two_le 3) F ⟨7, by decide⟩ =
      FaceSemigroupAlgebrasLineArrangements.basis 3 (two_le 3) F ⟨7, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [-1, -1, -1] * [1, -1, -1] = [-1, -1, -1]
example (F : Type*) [Field F] :
    FaceSemigroupAlgebrasLineArrangements.basis 3 (two_le 3) F ⟨12, by decide⟩ * FaceSemigroupAlgebrasLineArrangements.basis 3 (two_le 3) F ⟨7, by decide⟩ =
      FaceSemigroupAlgebrasLineArrangements.basis 3 (two_le 3) F ⟨12, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [1, -1, -1] * [-1, 1, 1] = [1, -1, -1]
example (F : Type*) [Field F] :
    FaceSemigroupAlgebrasLineArrangements.basis 3 (two_le 3) F ⟨7, by decide⟩ * FaceSemigroupAlgebrasLineArrangements.basis 3 (two_le 3) F ⟨10, by decide⟩ =
      FaceSemigroupAlgebrasLineArrangements.basis 3 (two_le 3) F ⟨7, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [-1, -1, 0] * [-1, -1, -1] = [-1, -1, -1]
example (F : Type*) [Field F] :
    FaceSemigroupAlgebrasLineArrangements.basis 3 (two_le 3) F ⟨6, by decide⟩ * FaceSemigroupAlgebrasLineArrangements.basis 3 (two_le 3) F ⟨12, by decide⟩ =
      FaceSemigroupAlgebrasLineArrangements.basis 3 (two_le 3) F ⟨12, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [1, 1, 0] * [0, -1, -1] = [1, 1, -1]
example (F : Type*) [Field F] :
    FaceSemigroupAlgebrasLineArrangements.basis 3 (two_le 3) F ⟨3, by decide⟩ * FaceSemigroupAlgebrasLineArrangements.basis 3 (two_le 3) F ⟨1, by decide⟩ =
      FaceSemigroupAlgebrasLineArrangements.basis 3 (two_le 3) F ⟨8, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [1, -1, -1] * [0, 0, 0] = [1, -1, -1]
example (F : Type*) [Field F] :
    FaceSemigroupAlgebrasLineArrangements.basis 3 (two_le 3) F ⟨7, by decide⟩ * FaceSemigroupAlgebrasLineArrangements.basis 3 (two_le 3) F ⟨0, by decide⟩ =
      FaceSemigroupAlgebrasLineArrangements.basis 3 (two_le 3) F ⟨7, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [-1, -1, 0] * [-1, -1, 0] = [-1, -1, 0]
example (F : Type*) [Field F] :
    FaceSemigroupAlgebrasLineArrangements.basis 3 (two_le 3) F ⟨6, by decide⟩ * FaceSemigroupAlgebrasLineArrangements.basis 3 (two_le 3) F ⟨6, by decide⟩ =
      FaceSemigroupAlgebrasLineArrangements.basis 3 (two_le 3) F ⟨6, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [1, 1, 1] * [-1, -1, -1] = [1, 1, 1]
example (F : Type*) [Field F] :
    FaceSemigroupAlgebrasLineArrangements.basis 3 (two_le 3) F ⟨9, by decide⟩ * FaceSemigroupAlgebrasLineArrangements.basis 3 (two_le 3) F ⟨12, by decide⟩ =
      FaceSemigroupAlgebrasLineArrangements.basis 3 (two_le 3) F ⟨9, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [-1, -1, -1] * [0, 0, 0] = [-1, -1, -1]
example (F : Type*) [Field F] :
    FaceSemigroupAlgebrasLineArrangements.basis 3 (two_le 3) F ⟨12, by decide⟩ * FaceSemigroupAlgebrasLineArrangements.basis 3 (two_le 3) F ⟨0, by decide⟩ =
      FaceSemigroupAlgebrasLineArrangements.basis 3 (two_le 3) F ⟨12, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

example (F : Type*) [Field F] :
    lineArrangementFaceMultiplication 3 (two_le 3) F (FaceSemigroupAlgebrasLineArrangements.basis 3 (two_le 3) F ⟨2, by decide⟩) (FaceSemigroupAlgebrasLineArrangements.basis 3 (two_le 3) F ⟨9, by decide⟩) =
      FaceSemigroupAlgebrasLineArrangements.basis 3 (two_le 3) F ⟨8, by decide⟩ := by
  rw [lineArrangementFaceMultiplication, LinearMap.mul_apply']
  exact listMonoidTensor_basis_mul (by decide) (by decide)

/-! A commutator for `c` = 2: [0, -1] and [0, 1] do not commute. -/

example (F : Type*) [Field F] :
    lineArrangementFaceCommutator 2 (two_le 2) F (FaceSemigroupAlgebrasLineArrangements.basis 2 (two_le 2) F ⟨1, by decide⟩) (FaceSemigroupAlgebrasLineArrangements.basis 2 (two_le 2) F ⟨3, by decide⟩) =
      FaceSemigroupAlgebrasLineArrangements.basis 2 (two_le 2) F ⟨1, by decide⟩ - FaceSemigroupAlgebrasLineArrangements.basis 2 (two_le 2) F ⟨3, by decide⟩ := by
  have h₁ : FaceSemigroupAlgebrasLineArrangements.basis 2 (two_le 2) F ⟨1, by decide⟩ * FaceSemigroupAlgebrasLineArrangements.basis 2 (two_le 2) F ⟨3, by decide⟩ = FaceSemigroupAlgebrasLineArrangements.basis 2 (two_le 2) F ⟨1, by decide⟩ :=
    listMonoidTensor_basis_mul (by decide) (by decide)
  have h₂ : FaceSemigroupAlgebrasLineArrangements.basis 2 (two_le 2) F ⟨3, by decide⟩ * FaceSemigroupAlgebrasLineArrangements.basis 2 (two_le 2) F ⟨1, by decide⟩ = FaceSemigroupAlgebrasLineArrangements.basis 2 (two_le 2) F ⟨3, by decide⟩ :=
    listMonoidTensor_basis_mul (by decide) (by decide)
  rw [lineArrangementFaceCommutator, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.flip_apply,
    LinearMap.mul_apply', LinearMap.mul_apply', h₁, h₂]

/-! Squaring for `c` = 2, from the products of the 9 basis elements. -/

example (F : Type*) [Field F] :
    lineArrangementFaceSquaring 2 (two_le 2) F ⟨1, by decide⟩ =
      2 * X (⟨0, by decide⟩ : Fin (FaceSemigroupAlgebrasLineArrangements.faces 2).length) * X (⟨1, by decide⟩ : Fin (FaceSemigroupAlgebrasLineArrangements.faces 2).length) + X (⟨1, by decide⟩ : Fin (FaceSemigroupAlgebrasLineArrangements.faces 2).length) ^ 2 + X (⟨1, by decide⟩ : Fin (FaceSemigroupAlgebrasLineArrangements.faces 2).length) * X (⟨3, by decide⟩ : Fin (FaceSemigroupAlgebrasLineArrangements.faces 2).length) := by
  simp only [lineArrangementFaceSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    FaceSemigroupAlgebrasLineArrangements.basis, StructAlg.basis_repr, StructAlg.basis_mul_basis_apply,
    sum_fin_of_eq (show (FaceSemigroupAlgebrasLineArrangements.faces 2).length = 9 by decide), Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp (config := { decide := true }) [FaceSemigroupAlgebrasLineArrangements.tensor, listMonoidTensor]
  ring

example (F : Type*) [Field F] :
    lineArrangementFaceSquaring 2 (two_le 2) F ⟨5, by decide⟩ =
      2 * X (⟨0, by decide⟩ : Fin (FaceSemigroupAlgebrasLineArrangements.faces 2).length) * X (⟨5, by decide⟩ : Fin (FaceSemigroupAlgebrasLineArrangements.faces 2).length) + 2 * X (⟨1, by decide⟩ : Fin (FaceSemigroupAlgebrasLineArrangements.faces 2).length) * X (⟨2, by decide⟩ : Fin (FaceSemigroupAlgebrasLineArrangements.faces 2).length) + 2 * X (⟨1, by decide⟩ : Fin (FaceSemigroupAlgebrasLineArrangements.faces 2).length) * X (⟨5, by decide⟩ : Fin (FaceSemigroupAlgebrasLineArrangements.faces 2).length) + X (⟨1, by decide⟩ : Fin (FaceSemigroupAlgebrasLineArrangements.faces 2).length) * X (⟨6, by decide⟩ : Fin (FaceSemigroupAlgebrasLineArrangements.faces 2).length) + 2 * X (⟨2, by decide⟩ : Fin (FaceSemigroupAlgebrasLineArrangements.faces 2).length) * X (⟨5, by decide⟩ : Fin (FaceSemigroupAlgebrasLineArrangements.faces 2).length) + X (⟨2, by decide⟩ : Fin (FaceSemigroupAlgebrasLineArrangements.faces 2).length) * X (⟨8, by decide⟩ : Fin (FaceSemigroupAlgebrasLineArrangements.faces 2).length) + X (⟨3, by decide⟩ : Fin (FaceSemigroupAlgebrasLineArrangements.faces 2).length) * X (⟨5, by decide⟩ : Fin (FaceSemigroupAlgebrasLineArrangements.faces 2).length) + X (⟨4, by decide⟩ : Fin (FaceSemigroupAlgebrasLineArrangements.faces 2).length) * X (⟨5, by decide⟩ : Fin (FaceSemigroupAlgebrasLineArrangements.faces 2).length) + X (⟨5, by decide⟩ : Fin (FaceSemigroupAlgebrasLineArrangements.faces 2).length) ^ 2 + X (⟨5, by decide⟩ : Fin (FaceSemigroupAlgebrasLineArrangements.faces 2).length) * X (⟨6, by decide⟩ : Fin (FaceSemigroupAlgebrasLineArrangements.faces 2).length) + X (⟨5, by decide⟩ : Fin (FaceSemigroupAlgebrasLineArrangements.faces 2).length) * X (⟨7, by decide⟩ : Fin (FaceSemigroupAlgebrasLineArrangements.faces 2).length) + X (⟨5, by decide⟩ : Fin (FaceSemigroupAlgebrasLineArrangements.faces 2).length) * X (⟨8, by decide⟩ : Fin (FaceSemigroupAlgebrasLineArrangements.faces 2).length) := by
  simp only [lineArrangementFaceSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    FaceSemigroupAlgebrasLineArrangements.basis, StructAlg.basis_repr, StructAlg.basis_mul_basis_apply,
    sum_fin_of_eq (show (FaceSemigroupAlgebrasLineArrangements.faces 2).length = 9 by decide), Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp (config := { decide := true }) [FaceSemigroupAlgebrasLineArrangements.tensor, listMonoidTensor]
  ring

end Catalogue.Tests.FaceSemigroupAlgebrasLineArrangements
