import Catalogue.PartialRotationMonoidAlgebras

/-! Checks of the partial rotation monoid algebra definitions against the records O000290, M000540,
M000879, M000880, and M000914. The elements, their order, the products, and the other values below
were computed outside Lean from the records' text: the restrictions of the rotations `x ↦ x + j` of
`ℤ/n` to all subsets, with the residue `x` written as the point `x + 1`, written as words with `0`
outside the domain, deduplicated, sorted lexicographically, and composed by `(στ)(x) = σ(τ(x))`. -/

namespace Catalogue.Tests.PartialRotationMonoidAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-! The number of elements is `n(2^n - 1) + 1`, which is `2, 7, 22, 61` for `n = 1, 2, 3, 4`. -/

example : (PartialRotationMonoidAlgebras.monoid 1).elems.length = 2 := by decide

example : (PartialRotationMonoidAlgebras.monoid 2).elems.length = 7 := by decide

example : (PartialRotationMonoidAlgebras.monoid 3).elems.length = 22 := by decide

example : (PartialRotationMonoidAlgebras.monoid 4).elems.length = 61 := by decide

/-! The elements for `n = 3`, in the order of the basis. -/

example : (PartialRotationMonoidAlgebras.monoid 3).elems =
    [[0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 1, 0], [0, 1, 2], [0, 2, 0], [0, 2, 3], [0, 3, 0], [0, 3, 1], [1, 0, 0], [1, 0, 3], [1, 2, 0], [1, 2, 3], [2, 0, 0], [2, 0, 1], [2, 3, 0], [2, 3, 1], [3, 0, 0], [3, 0, 2], [3, 1, 0], [3, 1, 2]] := by
  decide

/-! Products of basis elements for `n = 3`. -/

-- [0, 1, 0] * [3, 0, 0] = [0, 0, 0]
example (F : Type*) [Field F] :
    PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 4) * PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 18) =
      PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 0) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [0, 0, 2] * [0, 3, 0] = [0, 2, 0]
example (F : Type*) [Field F] :
    PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 2) * PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 8) =
      PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 6) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [0, 0, 3] * [2, 0, 1] = [0, 0, 0]
example (F : Type*) [Field F] :
    PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 3) * PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 15) =
      PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 0) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [2, 0, 0] * [2, 0, 1] = [0, 0, 2]
example (F : Type*) [Field F] :
    PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 14) * PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 15) =
      PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 2) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [3, 1, 0] * [1, 2, 0] = [3, 1, 0]
example (F : Type*) [Field F] :
    PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 20) * PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 12) =
      PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 20) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [0, 2, 0] * [0, 0, 3] = [0, 0, 0]
example (F : Type*) [Field F] :
    PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 6) * PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 3) =
      PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 0) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [2, 0, 1] * [0, 0, 0] = [0, 0, 0]
example (F : Type*) [Field F] :
    PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 15) * PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 0) =
      PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 0) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [1, 2, 0] * [1, 2, 3] = [1, 2, 0]
example (F : Type*) [Field F] :
    PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 12) * PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 13) =
      PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 12) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [3, 0, 2] * [0, 0, 0] = [0, 0, 0]
example (F : Type*) [Field F] :
    PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 19) * PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 0) =
      PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 0) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [2, 0, 0] * [0, 3, 0] = [0, 0, 0]
example (F : Type*) [Field F] :
    PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 14) * PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 8) =
      PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 0) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [0, 2, 3] * [3, 0, 0] = [3, 0, 0]
example (F : Type*) [Field F] :
    PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 7) * PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 18) =
      PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 18) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [0, 0, 3] * [1, 0, 0] = [0, 0, 0]
example (F : Type*) [Field F] :
    PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 3) * PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 10) =
      PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 0) :=
  ListMonoid.basis_mul_basis _ F (by decide)

example (F : Type*) [Field F] : (1 : PartialRotationMonoidAlgebras 3 F) = PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 13) :=
  ListMonoid.one_eq_basis _ F (by decide)

example (F : Type*) [Field F] :
    partialRotationMonoidMultiplication 3 F (PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 4)) (PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 18)) =
      PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 0) := by
  rw [partialRotationMonoidMultiplication, LinearMap.mul_apply']
  exact ListMonoid.basis_mul_basis _ F (by decide)

/-! A commutator for `n = 2`: [0, 1] and [0, 2] do not commute. -/

example (F : Type*) [Field F] :
    partialRotationMonoidCommutator 2 F (PartialRotationMonoidAlgebras.basis 2 F ((PartialRotationMonoidAlgebras.monoid 2).index 1)) (PartialRotationMonoidAlgebras.basis 2 F ((PartialRotationMonoidAlgebras.monoid 2).index 2)) =
      PartialRotationMonoidAlgebras.basis 2 F ((PartialRotationMonoidAlgebras.monoid 2).index 1) - PartialRotationMonoidAlgebras.basis 2 F ((PartialRotationMonoidAlgebras.monoid 2).index 0) := by
  have h₁ : PartialRotationMonoidAlgebras.basis 2 F ((PartialRotationMonoidAlgebras.monoid 2).index 1) * PartialRotationMonoidAlgebras.basis 2 F ((PartialRotationMonoidAlgebras.monoid 2).index 2) = PartialRotationMonoidAlgebras.basis 2 F ((PartialRotationMonoidAlgebras.monoid 2).index 1) :=
    ListMonoid.basis_mul_basis _ F (by decide)
  have h₂ : PartialRotationMonoidAlgebras.basis 2 F ((PartialRotationMonoidAlgebras.monoid 2).index 2) * PartialRotationMonoidAlgebras.basis 2 F ((PartialRotationMonoidAlgebras.monoid 2).index 1) = PartialRotationMonoidAlgebras.basis 2 F ((PartialRotationMonoidAlgebras.monoid 2).index 0) :=
    ListMonoid.basis_mul_basis _ F (by decide)
  simp [partialRotationMonoidCommutator, h₁, h₂]

/-! Squaring for `n = 1`, from the products of the 2 basis elements. -/

example (F : Type*) [Field F] :
    partialRotationMonoidSquaring 1 F ((PartialRotationMonoidAlgebras.monoid 1).index 0) =
      X ((PartialRotationMonoidAlgebras.monoid 1).index 0) ^ 2 + 2 * X ((PartialRotationMonoidAlgebras.monoid 1).index 0) * X ((PartialRotationMonoidAlgebras.monoid 1).index 1) := by
  simp only [partialRotationMonoidSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    PartialRotationMonoidAlgebras.basis, ListMonoid.basis_repr_mul,
    sum_fin_of_eq (show (PartialRotationMonoidAlgebras.monoid 1).elems.length = 2 by decide), Fin.sum_univ_two]
  simp (config := { decide := true }) [ListMonoid.index]
  ring

example (F : Type*) [Field F] :
    partialRotationMonoidSquaring 1 F ((PartialRotationMonoidAlgebras.monoid 1).index 1) =
      X ((PartialRotationMonoidAlgebras.monoid 1).index 1) ^ 2 := by
  simp only [partialRotationMonoidSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    PartialRotationMonoidAlgebras.basis, ListMonoid.basis_repr_mul,
    sum_fin_of_eq (show (PartialRotationMonoidAlgebras.monoid 1).elems.length = 2 by decide), Fin.sum_univ_two]
  simp (config := { decide := true }) [ListMonoid.index]
  ring

/-! Squaring for `n = 2`, from the products of the 7 basis elements, in a noncommutative case. -/

example (F : Type*) [Field F] :
    partialRotationMonoidSquaring 2 F ((PartialRotationMonoidAlgebras.monoid 2).index 0) =
      X ((PartialRotationMonoidAlgebras.monoid 2).index 0) ^ 2 + 2 * X ((PartialRotationMonoidAlgebras.monoid 2).index 0) * X ((PartialRotationMonoidAlgebras.monoid 2).index 1) + 2 * X ((PartialRotationMonoidAlgebras.monoid 2).index 0) * X ((PartialRotationMonoidAlgebras.monoid 2).index 2) + 2 * X ((PartialRotationMonoidAlgebras.monoid 2).index 0) * X ((PartialRotationMonoidAlgebras.monoid 2).index 3) + 2 * X ((PartialRotationMonoidAlgebras.monoid 2).index 0) * X ((PartialRotationMonoidAlgebras.monoid 2).index 4) + 2 * X ((PartialRotationMonoidAlgebras.monoid 2).index 0) * X ((PartialRotationMonoidAlgebras.monoid 2).index 5) + 2 * X ((PartialRotationMonoidAlgebras.monoid 2).index 0) * X ((PartialRotationMonoidAlgebras.monoid 2).index 6) + X ((PartialRotationMonoidAlgebras.monoid 2).index 1) ^ 2 + X ((PartialRotationMonoidAlgebras.monoid 2).index 1) * X ((PartialRotationMonoidAlgebras.monoid 2).index 2) + X ((PartialRotationMonoidAlgebras.monoid 2).index 1) * X ((PartialRotationMonoidAlgebras.monoid 2).index 3) + 2 * X ((PartialRotationMonoidAlgebras.monoid 2).index 2) * X ((PartialRotationMonoidAlgebras.monoid 2).index 3) + X ((PartialRotationMonoidAlgebras.monoid 2).index 2) * X ((PartialRotationMonoidAlgebras.monoid 2).index 5) + X ((PartialRotationMonoidAlgebras.monoid 2).index 3) * X ((PartialRotationMonoidAlgebras.monoid 2).index 5) + X ((PartialRotationMonoidAlgebras.monoid 2).index 5) ^ 2 := by
  simp only [partialRotationMonoidSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    PartialRotationMonoidAlgebras.basis, ListMonoid.basis_repr_mul,
    sum_fin_of_eq (show (PartialRotationMonoidAlgebras.monoid 2).elems.length = 7 by decide), Fin.sum_univ_seven]
  simp (config := { decide := true }) [ListMonoid.index]
  ring

example (F : Type*) [Field F] :
    partialRotationMonoidSquaring 2 F ((PartialRotationMonoidAlgebras.monoid 2).index 1) =
      X ((PartialRotationMonoidAlgebras.monoid 2).index 1) * X ((PartialRotationMonoidAlgebras.monoid 2).index 2) + X ((PartialRotationMonoidAlgebras.monoid 2).index 1) * X ((PartialRotationMonoidAlgebras.monoid 2).index 3) + 2 * X ((PartialRotationMonoidAlgebras.monoid 2).index 1) * X ((PartialRotationMonoidAlgebras.monoid 2).index 4) + X ((PartialRotationMonoidAlgebras.monoid 2).index 2) * X ((PartialRotationMonoidAlgebras.monoid 2).index 6) + X ((PartialRotationMonoidAlgebras.monoid 2).index 3) * X ((PartialRotationMonoidAlgebras.monoid 2).index 6) := by
  simp only [partialRotationMonoidSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    PartialRotationMonoidAlgebras.basis, ListMonoid.basis_repr_mul,
    sum_fin_of_eq (show (PartialRotationMonoidAlgebras.monoid 2).elems.length = 7 by decide), Fin.sum_univ_seven]
  simp (config := { decide := true }) [ListMonoid.index]
  ring

/-! The anti-involution `e_σ ↦ e_{σ⁻¹}` for `n = 3`, on every basis element. -/

-- [0, 0, 0]⁻¹ = [0, 0, 0]
example (F : Type*) [Field F] :
    partialRotationMonoidAntiInvolution 3 F (PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 0)) = PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 0) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [0, 0, 1]⁻¹ = [3, 0, 0]
example (F : Type*) [Field F] :
    partialRotationMonoidAntiInvolution 3 F (PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 1)) = PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 18) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [0, 0, 2]⁻¹ = [0, 3, 0]
example (F : Type*) [Field F] :
    partialRotationMonoidAntiInvolution 3 F (PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 2)) = PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 8) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [0, 0, 3]⁻¹ = [0, 0, 3]
example (F : Type*) [Field F] :
    partialRotationMonoidAntiInvolution 3 F (PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 3)) = PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 3) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [0, 1, 0]⁻¹ = [2, 0, 0]
example (F : Type*) [Field F] :
    partialRotationMonoidAntiInvolution 3 F (PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 4)) = PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 14) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [0, 1, 2]⁻¹ = [2, 3, 0]
example (F : Type*) [Field F] :
    partialRotationMonoidAntiInvolution 3 F (PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 5)) = PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 16) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [0, 2, 0]⁻¹ = [0, 2, 0]
example (F : Type*) [Field F] :
    partialRotationMonoidAntiInvolution 3 F (PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 6)) = PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 6) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [0, 2, 3]⁻¹ = [0, 2, 3]
example (F : Type*) [Field F] :
    partialRotationMonoidAntiInvolution 3 F (PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 7)) = PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 7) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [0, 3, 0]⁻¹ = [0, 0, 2]
example (F : Type*) [Field F] :
    partialRotationMonoidAntiInvolution 3 F (PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 8)) = PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 2) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [0, 3, 1]⁻¹ = [3, 0, 2]
example (F : Type*) [Field F] :
    partialRotationMonoidAntiInvolution 3 F (PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 9)) = PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 19) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [1, 0, 0]⁻¹ = [1, 0, 0]
example (F : Type*) [Field F] :
    partialRotationMonoidAntiInvolution 3 F (PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 10)) = PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 10) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [1, 0, 3]⁻¹ = [1, 0, 3]
example (F : Type*) [Field F] :
    partialRotationMonoidAntiInvolution 3 F (PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 11)) = PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 11) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [1, 2, 0]⁻¹ = [1, 2, 0]
example (F : Type*) [Field F] :
    partialRotationMonoidAntiInvolution 3 F (PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 12)) = PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 12) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [1, 2, 3]⁻¹ = [1, 2, 3]
example (F : Type*) [Field F] :
    partialRotationMonoidAntiInvolution 3 F (PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 13)) = PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 13) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [2, 0, 0]⁻¹ = [0, 1, 0]
example (F : Type*) [Field F] :
    partialRotationMonoidAntiInvolution 3 F (PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 14)) = PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 4) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [2, 0, 1]⁻¹ = [3, 1, 0]
example (F : Type*) [Field F] :
    partialRotationMonoidAntiInvolution 3 F (PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 15)) = PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 20) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [2, 3, 0]⁻¹ = [0, 1, 2]
example (F : Type*) [Field F] :
    partialRotationMonoidAntiInvolution 3 F (PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 16)) = PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 5) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [2, 3, 1]⁻¹ = [3, 1, 2]
example (F : Type*) [Field F] :
    partialRotationMonoidAntiInvolution 3 F (PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 17)) = PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 21) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [3, 0, 0]⁻¹ = [0, 0, 1]
example (F : Type*) [Field F] :
    partialRotationMonoidAntiInvolution 3 F (PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 18)) = PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 1) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [3, 0, 2]⁻¹ = [0, 3, 1]
example (F : Type*) [Field F] :
    partialRotationMonoidAntiInvolution 3 F (PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 19)) = PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 9) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [3, 1, 0]⁻¹ = [2, 0, 1]
example (F : Type*) [Field F] :
    partialRotationMonoidAntiInvolution 3 F (PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 20)) = PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 15) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [3, 1, 2]⁻¹ = [2, 3, 1]
example (F : Type*) [Field F] :
    partialRotationMonoidAntiInvolution 3 F (PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 21)) = PartialRotationMonoidAlgebras.basis 3 F ((PartialRotationMonoidAlgebras.monoid 3).index 17) :=
  basisRelabel_basis _ _ (by decide) (by decide)

end Catalogue.Tests.PartialRotationMonoidAlgebras
