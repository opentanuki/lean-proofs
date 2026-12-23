import Catalogue.PartialCyclicShiftMonoidAlgebras

/-! Checks of the partial cyclic shift monoid algebra definitions against the records O000291,
M000541, M000881, M000882, and M000915. The elements, their order, the products, and the other
values below were computed outside Lean from the records' text: the partial bijections `σ` with
domain `a_1 < ⋯ < a_k` and image `b_1 < ⋯ < b_k` such that `σ(a_i) = b_{i+j}` (indices modulo `k`)
for some `j`, written as words `σ(1) ⋯ σ(n)` with `0` outside the domain, sorted lexicographically,
and composed by `(στ)(x) = σ(τ(x))`; the Python model also checks that they are closed under
composition and inverses for `n ≤ 4`. -/

namespace Catalogue.Tests.PartialCyclicShiftMonoidAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-! The number of elements is `1 + ∑_{k=1}^{n} k C(n, k)^2`, which is `2, 7, 31` for `n = 1, 2, 3`. -/

example : (PartialCyclicShiftMonoidAlgebras.elems 1).length = 2 := by decide

example : (PartialCyclicShiftMonoidAlgebras.elems 2).length = 7 := by decide

example : (PartialCyclicShiftMonoidAlgebras.elems 3).length = 31 := by decide

/-! The elements for `n` = 2, in the order of the basis. -/

example : (PartialCyclicShiftMonoidAlgebras.elems 2) =
    [[0, 0], [0, 1], [0, 2], [1, 0], [1, 2], [2, 0], [2, 1]] := by
  decide

/-! Products of basis elements for `n` = 3. -/

-- [0, 1, 0] * [1, 3, 0] = [0, 0, 0]
example (F : Type*) [Field F] :
    PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨4, by decide⟩ * PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨18, by decide⟩ =
      PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨0, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [3, 0, 2] * [3, 0, 0] = [2, 0, 0]
example (F : Type*) [Field F] :
    PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨27, by decide⟩ * PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨25, by decide⟩ =
      PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨19, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [2, 3, 1] * [0, 0, 2] = [0, 0, 3]
example (F : Type*) [Field F] :
    PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨24, by decide⟩ * PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨2, by decide⟩ =
      PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨3, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [0, 2, 1] * [0, 0, 3] = [0, 0, 1]
example (F : Type*) [Field F] :
    PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨8, by decide⟩ * PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨3, by decide⟩ =
      PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨1, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [1, 0, 3] * [2, 3, 1] = [0, 3, 1]
example (F : Type*) [Field F] :
    PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨15, by decide⟩ * PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨24, by decide⟩ =
      PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨11, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [1, 0, 2] * [1, 0, 3] = [1, 0, 2]
example (F : Type*) [Field F] :
    PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨14, by decide⟩ * PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨15, by decide⟩ =
      PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨14, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [2, 0, 1] * [0, 3, 2] = [0, 1, 0]
example (F : Type*) [Field F] :
    PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨20, by decide⟩ * PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨12, by decide⟩ =
      PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨4, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [3, 0, 0] * [0, 1, 3] = [0, 3, 0]
example (F : Type*) [Field F] :
    PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨25, by decide⟩ * PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨6, by decide⟩ =
      PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨10, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [0, 0, 3] * [1, 0, 3] = [0, 0, 3]
example (F : Type*) [Field F] :
    PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨3, by decide⟩ * PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨15, by decide⟩ =
      PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨3, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [0, 0, 0] * [3, 1, 0] = [0, 0, 0]
example (F : Type*) [Field F] :
    PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨0, by decide⟩ * PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨28, by decide⟩ =
      PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨0, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [3, 0, 1] * [0, 3, 2] = [0, 1, 0]
example (F : Type*) [Field F] :
    PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨26, by decide⟩ * PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨12, by decide⟩ =
      PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨4, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [1, 0, 0] * [2, 0, 0] = [0, 0, 0]
example (F : Type*) [Field F] :
    PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨13, by decide⟩ * PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨19, by decide⟩ =
      PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨0, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

example (F : Type*) [Field F] :
    partialCyclicShiftMonoidMultiplication 3 F (PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨4, by decide⟩) (PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨18, by decide⟩) =
      PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨0, by decide⟩ := by
  rw [partialCyclicShiftMonoidMultiplication, LinearMap.mul_apply']
  exact listMonoidTensor_basis_mul (by decide) (by decide)

/-! A commutator for `n` = 2: [0, 1] and [0, 2] do not commute. -/

example (F : Type*) [Field F] :
    partialCyclicShiftMonoidCommutator 2 F (PartialCyclicShiftMonoidAlgebras.basis 2 F ⟨1, by decide⟩) (PartialCyclicShiftMonoidAlgebras.basis 2 F ⟨2, by decide⟩) =
      PartialCyclicShiftMonoidAlgebras.basis 2 F ⟨1, by decide⟩ - PartialCyclicShiftMonoidAlgebras.basis 2 F ⟨0, by decide⟩ := by
  have h₁ : PartialCyclicShiftMonoidAlgebras.basis 2 F ⟨1, by decide⟩ * PartialCyclicShiftMonoidAlgebras.basis 2 F ⟨2, by decide⟩ = PartialCyclicShiftMonoidAlgebras.basis 2 F ⟨1, by decide⟩ :=
    listMonoidTensor_basis_mul (by decide) (by decide)
  have h₂ : PartialCyclicShiftMonoidAlgebras.basis 2 F ⟨2, by decide⟩ * PartialCyclicShiftMonoidAlgebras.basis 2 F ⟨1, by decide⟩ = PartialCyclicShiftMonoidAlgebras.basis 2 F ⟨0, by decide⟩ :=
    listMonoidTensor_basis_mul (by decide) (by decide)
  rw [partialCyclicShiftMonoidCommutator, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.flip_apply,
    LinearMap.mul_apply', LinearMap.mul_apply', h₁, h₂]

/-! Squaring for `n` = 1, from the products of the 2 basis elements. -/

example (F : Type*) [Field F] :
    partialCyclicShiftMonoidSquaring 1 F ⟨0, by decide⟩ =
      X (⟨0, by decide⟩ : Fin (PartialCyclicShiftMonoidAlgebras.elems 1).length) ^ 2 + 2 * X (⟨0, by decide⟩ : Fin (PartialCyclicShiftMonoidAlgebras.elems 1).length) * X (⟨1, by decide⟩ : Fin (PartialCyclicShiftMonoidAlgebras.elems 1).length) := by
  simp only [partialCyclicShiftMonoidSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    PartialCyclicShiftMonoidAlgebras.basis, StructAlg.basis_repr, StructAlg.basis_mul_basis_apply,
    sum_fin_of_eq (show (PartialCyclicShiftMonoidAlgebras.elems 1).length = 2 by decide), Fin.sum_univ_two]
  simp (config := { decide := true }) [PartialCyclicShiftMonoidAlgebras.tensor, listMonoidTensor]
  ring

example (F : Type*) [Field F] :
    partialCyclicShiftMonoidSquaring 1 F ⟨1, by decide⟩ =
      X (⟨1, by decide⟩ : Fin (PartialCyclicShiftMonoidAlgebras.elems 1).length) ^ 2 := by
  simp only [partialCyclicShiftMonoidSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    PartialCyclicShiftMonoidAlgebras.basis, StructAlg.basis_repr, StructAlg.basis_mul_basis_apply,
    sum_fin_of_eq (show (PartialCyclicShiftMonoidAlgebras.elems 1).length = 2 by decide), Fin.sum_univ_two]
  simp (config := { decide := true }) [PartialCyclicShiftMonoidAlgebras.tensor, listMonoidTensor]
  ring

/-! Squaring for `n` = 2, from the products of the 7 basis elements, in a noncommutative case. -/

example (F : Type*) [Field F] :
    partialCyclicShiftMonoidSquaring 2 F ⟨0, by decide⟩ =
      X (⟨0, by decide⟩ : Fin (PartialCyclicShiftMonoidAlgebras.elems 2).length) ^ 2 + 2 * X (⟨0, by decide⟩ : Fin (PartialCyclicShiftMonoidAlgebras.elems 2).length) * X (⟨1, by decide⟩ : Fin (PartialCyclicShiftMonoidAlgebras.elems 2).length) + 2 * X (⟨0, by decide⟩ : Fin (PartialCyclicShiftMonoidAlgebras.elems 2).length) * X (⟨2, by decide⟩ : Fin (PartialCyclicShiftMonoidAlgebras.elems 2).length) + 2 * X (⟨0, by decide⟩ : Fin (PartialCyclicShiftMonoidAlgebras.elems 2).length) * X (⟨3, by decide⟩ : Fin (PartialCyclicShiftMonoidAlgebras.elems 2).length) + 2 * X (⟨0, by decide⟩ : Fin (PartialCyclicShiftMonoidAlgebras.elems 2).length) * X (⟨4, by decide⟩ : Fin (PartialCyclicShiftMonoidAlgebras.elems 2).length) + 2 * X (⟨0, by decide⟩ : Fin (PartialCyclicShiftMonoidAlgebras.elems 2).length) * X (⟨5, by decide⟩ : Fin (PartialCyclicShiftMonoidAlgebras.elems 2).length) + 2 * X (⟨0, by decide⟩ : Fin (PartialCyclicShiftMonoidAlgebras.elems 2).length) * X (⟨6, by decide⟩ : Fin (PartialCyclicShiftMonoidAlgebras.elems 2).length) + X (⟨1, by decide⟩ : Fin (PartialCyclicShiftMonoidAlgebras.elems 2).length) ^ 2 + X (⟨1, by decide⟩ : Fin (PartialCyclicShiftMonoidAlgebras.elems 2).length) * X (⟨2, by decide⟩ : Fin (PartialCyclicShiftMonoidAlgebras.elems 2).length) + X (⟨1, by decide⟩ : Fin (PartialCyclicShiftMonoidAlgebras.elems 2).length) * X (⟨3, by decide⟩ : Fin (PartialCyclicShiftMonoidAlgebras.elems 2).length) + 2 * X (⟨2, by decide⟩ : Fin (PartialCyclicShiftMonoidAlgebras.elems 2).length) * X (⟨3, by decide⟩ : Fin (PartialCyclicShiftMonoidAlgebras.elems 2).length) + X (⟨2, by decide⟩ : Fin (PartialCyclicShiftMonoidAlgebras.elems 2).length) * X (⟨5, by decide⟩ : Fin (PartialCyclicShiftMonoidAlgebras.elems 2).length) + X (⟨3, by decide⟩ : Fin (PartialCyclicShiftMonoidAlgebras.elems 2).length) * X (⟨5, by decide⟩ : Fin (PartialCyclicShiftMonoidAlgebras.elems 2).length) + X (⟨5, by decide⟩ : Fin (PartialCyclicShiftMonoidAlgebras.elems 2).length) ^ 2 := by
  simp only [partialCyclicShiftMonoidSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    PartialCyclicShiftMonoidAlgebras.basis, StructAlg.basis_repr, StructAlg.basis_mul_basis_apply,
    sum_fin_of_eq (show (PartialCyclicShiftMonoidAlgebras.elems 2).length = 7 by decide), Fin.sum_univ_seven]
  simp (config := { decide := true }) [PartialCyclicShiftMonoidAlgebras.tensor, listMonoidTensor]
  ring

example (F : Type*) [Field F] :
    partialCyclicShiftMonoidSquaring 2 F ⟨1, by decide⟩ =
      X (⟨1, by decide⟩ : Fin (PartialCyclicShiftMonoidAlgebras.elems 2).length) * X (⟨2, by decide⟩ : Fin (PartialCyclicShiftMonoidAlgebras.elems 2).length) + X (⟨1, by decide⟩ : Fin (PartialCyclicShiftMonoidAlgebras.elems 2).length) * X (⟨3, by decide⟩ : Fin (PartialCyclicShiftMonoidAlgebras.elems 2).length) + 2 * X (⟨1, by decide⟩ : Fin (PartialCyclicShiftMonoidAlgebras.elems 2).length) * X (⟨4, by decide⟩ : Fin (PartialCyclicShiftMonoidAlgebras.elems 2).length) + X (⟨2, by decide⟩ : Fin (PartialCyclicShiftMonoidAlgebras.elems 2).length) * X (⟨6, by decide⟩ : Fin (PartialCyclicShiftMonoidAlgebras.elems 2).length) + X (⟨3, by decide⟩ : Fin (PartialCyclicShiftMonoidAlgebras.elems 2).length) * X (⟨6, by decide⟩ : Fin (PartialCyclicShiftMonoidAlgebras.elems 2).length) := by
  simp only [partialCyclicShiftMonoidSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    PartialCyclicShiftMonoidAlgebras.basis, StructAlg.basis_repr, StructAlg.basis_mul_basis_apply,
    sum_fin_of_eq (show (PartialCyclicShiftMonoidAlgebras.elems 2).length = 7 by decide), Fin.sum_univ_seven]
  simp (config := { decide := true }) [PartialCyclicShiftMonoidAlgebras.tensor, listMonoidTensor]
  ring

/-! The anti-involution `e_σ ↦ e_{σ⁻¹}` for `n` = 2, on every basis element. -/

example (F : Type*) [Field F] :
    partialCyclicShiftMonoidAntiInvolution 2 F (PartialCyclicShiftMonoidAlgebras.basis 2 F ⟨0, by decide⟩) = PartialCyclicShiftMonoidAlgebras.basis 2 F ⟨0, by decide⟩ :=
  basisRelabel_basis _ _ (by decide) (by decide)

example (F : Type*) [Field F] :
    partialCyclicShiftMonoidAntiInvolution 2 F (PartialCyclicShiftMonoidAlgebras.basis 2 F ⟨1, by decide⟩) = PartialCyclicShiftMonoidAlgebras.basis 2 F ⟨5, by decide⟩ :=
  basisRelabel_basis _ _ (by decide) (by decide)

example (F : Type*) [Field F] :
    partialCyclicShiftMonoidAntiInvolution 2 F (PartialCyclicShiftMonoidAlgebras.basis 2 F ⟨2, by decide⟩) = PartialCyclicShiftMonoidAlgebras.basis 2 F ⟨2, by decide⟩ :=
  basisRelabel_basis _ _ (by decide) (by decide)

example (F : Type*) [Field F] :
    partialCyclicShiftMonoidAntiInvolution 2 F (PartialCyclicShiftMonoidAlgebras.basis 2 F ⟨3, by decide⟩) = PartialCyclicShiftMonoidAlgebras.basis 2 F ⟨3, by decide⟩ :=
  basisRelabel_basis _ _ (by decide) (by decide)

example (F : Type*) [Field F] :
    partialCyclicShiftMonoidAntiInvolution 2 F (PartialCyclicShiftMonoidAlgebras.basis 2 F ⟨4, by decide⟩) = PartialCyclicShiftMonoidAlgebras.basis 2 F ⟨4, by decide⟩ :=
  basisRelabel_basis _ _ (by decide) (by decide)

example (F : Type*) [Field F] :
    partialCyclicShiftMonoidAntiInvolution 2 F (PartialCyclicShiftMonoidAlgebras.basis 2 F ⟨5, by decide⟩) = PartialCyclicShiftMonoidAlgebras.basis 2 F ⟨1, by decide⟩ :=
  basisRelabel_basis _ _ (by decide) (by decide)

example (F : Type*) [Field F] :
    partialCyclicShiftMonoidAntiInvolution 2 F (PartialCyclicShiftMonoidAlgebras.basis 2 F ⟨6, by decide⟩) = PartialCyclicShiftMonoidAlgebras.basis 2 F ⟨6, by decide⟩ :=
  basisRelabel_basis _ _ (by decide) (by decide)

/-! The anti-involution `e_σ ↦ e_{σ⁻¹}` for `n` = 3, on selected basis elements. -/

example (F : Type*) [Field F] :
    partialCyclicShiftMonoidAntiInvolution 3 F (PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨24, by decide⟩) = PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨29, by decide⟩ :=
  basisRelabel_basis _ _ (by decide) (by decide)

example (F : Type*) [Field F] :
    partialCyclicShiftMonoidAntiInvolution 3 F (PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨29, by decide⟩) = PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨24, by decide⟩ :=
  basisRelabel_basis _ _ (by decide) (by decide)

example (F : Type*) [Field F] :
    partialCyclicShiftMonoidAntiInvolution 3 F (PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨11, by decide⟩) = PartialCyclicShiftMonoidAlgebras.basis 3 F ⟨27, by decide⟩ :=
  basisRelabel_basis _ _ (by decide) (by decide)

end Catalogue.Tests.PartialCyclicShiftMonoidAlgebras
