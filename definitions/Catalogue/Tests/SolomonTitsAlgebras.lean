import Catalogue.SolomonTitsAlgebras

/-! Checks of the Solomon-Tits algebra definitions against the records O000298, M000548, M000895,
and M000896. The elements, their order, the products, and the other values below were computed
outside Lean from the records' text: all ordered set partitions of `{1, …, n}`, written as words of
block indices and sorted lexicographically, multiplied by listing the nonempty intersections `A_i ∩
B_j` in the lexicographic order of `(i, j)`. -/

namespace Catalogue.Tests.SolomonTitsAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-! The number of elements is the Fubini number, `1, 3, 13` for `n = 1, 2, 3`. -/

example : (SolomonTitsAlgebras.elems 1).length = 1 := by decide

example : (SolomonTitsAlgebras.elems 2).length = 3 := by decide

example : (SolomonTitsAlgebras.elems 3).length = 13 := by decide

/-! The elements for `n` = 3, in the order of the basis. -/

example : (SolomonTitsAlgebras.elems 3) =
    [[1, 1, 1], [1, 1, 2], [1, 2, 1], [1, 2, 2], [1, 2, 3], [1, 3, 2], [2, 1, 1], [2, 1, 2], [2, 1, 3], [2, 2, 1], [2, 3, 1], [3, 1, 2], [3, 2, 1]] := by
  decide

/-! Products of basis elements for `n` = 3. -/

-- [1, 2, 1] * [2, 2, 1] = [2, 3, 1]
example (F : Type*) [Field F] :
    SolomonTitsAlgebras.basis 3 F ⟨2, by decide⟩ * SolomonTitsAlgebras.basis 3 F ⟨9, by decide⟩ =
      SolomonTitsAlgebras.basis 3 F ⟨10, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [3, 2, 1] * [3, 2, 1] = [3, 2, 1]
example (F : Type*) [Field F] :
    SolomonTitsAlgebras.basis 3 F ⟨12, by decide⟩ * SolomonTitsAlgebras.basis 3 F ⟨12, by decide⟩ =
      SolomonTitsAlgebras.basis 3 F ⟨12, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [1, 1, 2] * [1, 2, 3] = [1, 2, 3]
example (F : Type*) [Field F] :
    SolomonTitsAlgebras.basis 3 F ⟨1, by decide⟩ * SolomonTitsAlgebras.basis 3 F ⟨4, by decide⟩ =
      SolomonTitsAlgebras.basis 3 F ⟨4, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [1, 1, 2] * [2, 1, 2] = [2, 1, 3]
example (F : Type*) [Field F] :
    SolomonTitsAlgebras.basis 3 F ⟨1, by decide⟩ * SolomonTitsAlgebras.basis 3 F ⟨7, by decide⟩ =
      SolomonTitsAlgebras.basis 3 F ⟨8, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [3, 2, 1] * [2, 1, 2] = [3, 2, 1]
example (F : Type*) [Field F] :
    SolomonTitsAlgebras.basis 3 F ⟨12, by decide⟩ * SolomonTitsAlgebras.basis 3 F ⟨7, by decide⟩ =
      SolomonTitsAlgebras.basis 3 F ⟨12, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [2, 1, 2] * [2, 3, 1] = [3, 1, 2]
example (F : Type*) [Field F] :
    SolomonTitsAlgebras.basis 3 F ⟨7, by decide⟩ * SolomonTitsAlgebras.basis 3 F ⟨10, by decide⟩ =
      SolomonTitsAlgebras.basis 3 F ⟨11, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [2, 1, 1] * [3, 2, 1] = [3, 2, 1]
example (F : Type*) [Field F] :
    SolomonTitsAlgebras.basis 3 F ⟨6, by decide⟩ * SolomonTitsAlgebras.basis 3 F ⟨12, by decide⟩ =
      SolomonTitsAlgebras.basis 3 F ⟨12, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [1, 2, 2] * [1, 1, 2] = [1, 2, 3]
example (F : Type*) [Field F] :
    SolomonTitsAlgebras.basis 3 F ⟨3, by decide⟩ * SolomonTitsAlgebras.basis 3 F ⟨1, by decide⟩ =
      SolomonTitsAlgebras.basis 3 F ⟨4, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [2, 1, 2] * [1, 1, 1] = [2, 1, 2]
example (F : Type*) [Field F] :
    SolomonTitsAlgebras.basis 3 F ⟨7, by decide⟩ * SolomonTitsAlgebras.basis 3 F ⟨0, by decide⟩ =
      SolomonTitsAlgebras.basis 3 F ⟨7, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [2, 1, 1] * [2, 1, 1] = [2, 1, 1]
example (F : Type*) [Field F] :
    SolomonTitsAlgebras.basis 3 F ⟨6, by decide⟩ * SolomonTitsAlgebras.basis 3 F ⟨6, by decide⟩ =
      SolomonTitsAlgebras.basis 3 F ⟨6, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [2, 2, 1] * [3, 2, 1] = [3, 2, 1]
example (F : Type*) [Field F] :
    SolomonTitsAlgebras.basis 3 F ⟨9, by decide⟩ * SolomonTitsAlgebras.basis 3 F ⟨12, by decide⟩ =
      SolomonTitsAlgebras.basis 3 F ⟨12, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [3, 2, 1] * [1, 1, 1] = [3, 2, 1]
example (F : Type*) [Field F] :
    SolomonTitsAlgebras.basis 3 F ⟨12, by decide⟩ * SolomonTitsAlgebras.basis 3 F ⟨0, by decide⟩ =
      SolomonTitsAlgebras.basis 3 F ⟨12, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

example (F : Type*) [Field F] :
    solomonTitsMultiplication 3 F (SolomonTitsAlgebras.basis 3 F ⟨2, by decide⟩) (SolomonTitsAlgebras.basis 3 F ⟨9, by decide⟩) =
      SolomonTitsAlgebras.basis 3 F ⟨10, by decide⟩ := by
  rw [solomonTitsMultiplication, LinearMap.mul_apply']
  exact listMonoidTensor_basis_mul (by decide) (by decide)

/-! A commutator for `n` = 2: [1, 2] and [2, 1] do not commute. -/

example (F : Type*) [Field F] :
    solomonTitsCommutator 2 F (SolomonTitsAlgebras.basis 2 F ⟨1, by decide⟩) (SolomonTitsAlgebras.basis 2 F ⟨2, by decide⟩) =
      SolomonTitsAlgebras.basis 2 F ⟨1, by decide⟩ - SolomonTitsAlgebras.basis 2 F ⟨2, by decide⟩ := by
  have h₁ : SolomonTitsAlgebras.basis 2 F ⟨1, by decide⟩ * SolomonTitsAlgebras.basis 2 F ⟨2, by decide⟩ = SolomonTitsAlgebras.basis 2 F ⟨1, by decide⟩ :=
    listMonoidTensor_basis_mul (by decide) (by decide)
  have h₂ : SolomonTitsAlgebras.basis 2 F ⟨2, by decide⟩ * SolomonTitsAlgebras.basis 2 F ⟨1, by decide⟩ = SolomonTitsAlgebras.basis 2 F ⟨2, by decide⟩ :=
    listMonoidTensor_basis_mul (by decide) (by decide)
  rw [solomonTitsCommutator, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.flip_apply,
    LinearMap.mul_apply', LinearMap.mul_apply', h₁, h₂]

/-! Squaring for `n` = 2, from the products of the 3 basis elements. -/

example (F : Type*) [Field F] :
    solomonTitsSquaring 2 F ⟨0, by decide⟩ =
      X (⟨0, by decide⟩ : Fin (SolomonTitsAlgebras.elems 2).length) ^ 2 := by
  simp only [solomonTitsSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    SolomonTitsAlgebras.basis, StructAlg.basis_repr, StructAlg.basis_mul_basis_apply,
    sum_fin_of_eq (show (SolomonTitsAlgebras.elems 2).length = 3 by decide), Fin.sum_univ_three]
  simp (config := { decide := true }) [SolomonTitsAlgebras.tensor, listMonoidTensor]
  ring

example (F : Type*) [Field F] :
    solomonTitsSquaring 2 F ⟨1, by decide⟩ =
      2 * X (⟨0, by decide⟩ : Fin (SolomonTitsAlgebras.elems 2).length) * X (⟨1, by decide⟩ : Fin (SolomonTitsAlgebras.elems 2).length) + X (⟨1, by decide⟩ : Fin (SolomonTitsAlgebras.elems 2).length) ^ 2 + X (⟨1, by decide⟩ : Fin (SolomonTitsAlgebras.elems 2).length) * X (⟨2, by decide⟩ : Fin (SolomonTitsAlgebras.elems 2).length) := by
  simp only [solomonTitsSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    SolomonTitsAlgebras.basis, StructAlg.basis_repr, StructAlg.basis_mul_basis_apply,
    sum_fin_of_eq (show (SolomonTitsAlgebras.elems 2).length = 3 by decide), Fin.sum_univ_three]
  simp (config := { decide := true }) [SolomonTitsAlgebras.tensor, listMonoidTensor]
  ring

example (F : Type*) [Field F] :
    solomonTitsSquaring 2 F ⟨2, by decide⟩ =
      2 * X (⟨0, by decide⟩ : Fin (SolomonTitsAlgebras.elems 2).length) * X (⟨2, by decide⟩ : Fin (SolomonTitsAlgebras.elems 2).length) + X (⟨1, by decide⟩ : Fin (SolomonTitsAlgebras.elems 2).length) * X (⟨2, by decide⟩ : Fin (SolomonTitsAlgebras.elems 2).length) + X (⟨2, by decide⟩ : Fin (SolomonTitsAlgebras.elems 2).length) ^ 2 := by
  simp only [solomonTitsSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    SolomonTitsAlgebras.basis, StructAlg.basis_repr, StructAlg.basis_mul_basis_apply,
    sum_fin_of_eq (show (SolomonTitsAlgebras.elems 2).length = 3 by decide), Fin.sum_univ_three]
  simp (config := { decide := true }) [SolomonTitsAlgebras.tensor, listMonoidTensor]
  ring

end Catalogue.Tests.SolomonTitsAlgebras
