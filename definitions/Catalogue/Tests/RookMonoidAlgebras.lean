import Catalogue.RookMonoidAlgebras

/-! Checks of the rook monoid algebra definitions against the records O000288, M000538, M000875,
M000876, and M000912. The elements, their order, the products, and the other values below were
computed outside Lean from the records' text: the partial bijections `σ : D → E` enumerated by their
domains, images, and bijections, written as words `σ(1) ⋯ σ(n)` with `0` outside the domain and
sorted lexicographically, and composed by `(στ)(x) = σ(τ(x))`. -/

namespace Catalogue.Tests.RookMonoidAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-! The number of elements is `∑_k C(n, k)^2 k!`, which is `2, 7, 34` for `n = 1, 2, 3`. -/

example : (RookMonoidAlgebras.monoid 1).elems.length = 2 := by decide

example : (RookMonoidAlgebras.monoid 2).elems.length = 7 := by decide

example : (RookMonoidAlgebras.monoid 3).elems.length = 34 := by decide

/-! The elements for `n = 2`, in the order of the basis. -/

example : (RookMonoidAlgebras.monoid 2).elems =
    [[0, 0], [0, 1], [0, 2], [1, 0], [1, 2], [2, 0], [2, 1]] := by
  decide

/-! Products of basis elements for `n = 3`. -/

-- [0, 2, 1] * [0, 1, 0] = [0, 0, 0]
example (F : Type*) [Field F] :
    RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 8) * RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 4) =
      RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 0) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [1, 2, 0] * [0, 2, 0] = [0, 2, 0]
example (F : Type*) [Field F] :
    RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 16) * RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 7) =
      RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 7) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [3, 1, 2] * [3, 0, 1] = [2, 0, 3]
example (F : Type*) [Field F] :
    RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 31) * RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 28) =
      RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 22) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [3, 1, 0] * [2, 1, 3] = [1, 3, 0]
example (F : Type*) [Field F] :
    RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 30) * RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 24) =
      RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 18) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [1, 0, 0] * [0, 1, 3] = [0, 1, 0]
example (F : Type*) [Field F] :
    RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 13) * RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 6) =
      RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 4) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [3, 1, 2] * [0, 0, 1] = [0, 0, 3]
example (F : Type*) [Field F] :
    RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 31) * RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 1) =
      RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 3) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [2, 1, 3] * [3, 0, 0] = [3, 0, 0]
example (F : Type*) [Field F] :
    RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 24) * RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 27) =
      RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 27) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [0, 0, 0] * [3, 0, 1] = [0, 0, 0]
example (F : Type*) [Field F] :
    RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 0) * RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 28) =
      RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 0) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [1, 2, 3] * [1, 0, 2] = [1, 0, 2]
example (F : Type*) [Field F] :
    RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 17) * RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 14) =
      RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 14) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [0, 1, 3] * [2, 0, 0] = [1, 0, 0]
example (F : Type*) [Field F] :
    RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 6) * RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 20) =
      RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 13) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [0, 0, 1] * [0, 0, 1] = [0, 0, 0]
example (F : Type*) [Field F] :
    RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 1) * RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 1) =
      RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 0) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [0, 0, 1] * [0, 0, 0] = [0, 0, 0]
example (F : Type*) [Field F] :
    RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 1) * RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 0) =
      RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 0) :=
  ListMonoid.basis_mul_basis _ F (by decide)

example (F : Type*) [Field F] : (1 : RookMonoidAlgebras 3 F) = RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 17) :=
  ListMonoid.one_eq_basis _ F (by decide)

example (F : Type*) [Field F] :
    rookMonoidMultiplication 3 F (RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 8)) (RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 4)) =
      RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 0) := by
  rw [rookMonoidMultiplication, LinearMap.mul_apply']
  exact ListMonoid.basis_mul_basis _ F (by decide)

/-! A commutator for `n = 2`: [0, 1] and [0, 2] do not commute. -/

example (F : Type*) [Field F] :
    rookMonoidCommutator 2 F (RookMonoidAlgebras.basis 2 F ((RookMonoidAlgebras.monoid 2).index 1)) (RookMonoidAlgebras.basis 2 F ((RookMonoidAlgebras.monoid 2).index 2)) =
      RookMonoidAlgebras.basis 2 F ((RookMonoidAlgebras.monoid 2).index 1) - RookMonoidAlgebras.basis 2 F ((RookMonoidAlgebras.monoid 2).index 0) := by
  have h₁ : RookMonoidAlgebras.basis 2 F ((RookMonoidAlgebras.monoid 2).index 1) * RookMonoidAlgebras.basis 2 F ((RookMonoidAlgebras.monoid 2).index 2) = RookMonoidAlgebras.basis 2 F ((RookMonoidAlgebras.monoid 2).index 1) :=
    ListMonoid.basis_mul_basis _ F (by decide)
  have h₂ : RookMonoidAlgebras.basis 2 F ((RookMonoidAlgebras.monoid 2).index 2) * RookMonoidAlgebras.basis 2 F ((RookMonoidAlgebras.monoid 2).index 1) = RookMonoidAlgebras.basis 2 F ((RookMonoidAlgebras.monoid 2).index 0) :=
    ListMonoid.basis_mul_basis _ F (by decide)
  simp [rookMonoidCommutator, h₁, h₂]

/-! Squaring for `n = 1`, from the products of the 2 basis elements. -/

example (F : Type*) [Field F] :
    rookMonoidSquaring 1 F ((RookMonoidAlgebras.monoid 1).index 0) =
      X ((RookMonoidAlgebras.monoid 1).index 0) ^ 2 + 2 * X ((RookMonoidAlgebras.monoid 1).index 0) * X ((RookMonoidAlgebras.monoid 1).index 1) := by
  simp only [rookMonoidSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    RookMonoidAlgebras.basis, ListMonoid.basis_repr_mul,
    sum_fin_of_eq (show (RookMonoidAlgebras.monoid 1).elems.length = 2 by decide), Fin.sum_univ_two]
  simp (config := { decide := true }) [ListMonoid.index]
  ring

example (F : Type*) [Field F] :
    rookMonoidSquaring 1 F ((RookMonoidAlgebras.monoid 1).index 1) =
      X ((RookMonoidAlgebras.monoid 1).index 1) ^ 2 := by
  simp only [rookMonoidSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    RookMonoidAlgebras.basis, ListMonoid.basis_repr_mul,
    sum_fin_of_eq (show (RookMonoidAlgebras.monoid 1).elems.length = 2 by decide), Fin.sum_univ_two]
  simp (config := { decide := true }) [ListMonoid.index]
  ring

/-! Squaring for `n = 2`, from the products of the 7 basis elements, in a noncommutative case. -/

example (F : Type*) [Field F] :
    rookMonoidSquaring 2 F ((RookMonoidAlgebras.monoid 2).index 0) =
      X ((RookMonoidAlgebras.monoid 2).index 0) ^ 2 + 2 * X ((RookMonoidAlgebras.monoid 2).index 0) * X ((RookMonoidAlgebras.monoid 2).index 1) + 2 * X ((RookMonoidAlgebras.monoid 2).index 0) * X ((RookMonoidAlgebras.monoid 2).index 2) + 2 * X ((RookMonoidAlgebras.monoid 2).index 0) * X ((RookMonoidAlgebras.monoid 2).index 3) + 2 * X ((RookMonoidAlgebras.monoid 2).index 0) * X ((RookMonoidAlgebras.monoid 2).index 4) + 2 * X ((RookMonoidAlgebras.monoid 2).index 0) * X ((RookMonoidAlgebras.monoid 2).index 5) + 2 * X ((RookMonoidAlgebras.monoid 2).index 0) * X ((RookMonoidAlgebras.monoid 2).index 6) + X ((RookMonoidAlgebras.monoid 2).index 1) ^ 2 + X ((RookMonoidAlgebras.monoid 2).index 1) * X ((RookMonoidAlgebras.monoid 2).index 2) + X ((RookMonoidAlgebras.monoid 2).index 1) * X ((RookMonoidAlgebras.monoid 2).index 3) + 2 * X ((RookMonoidAlgebras.monoid 2).index 2) * X ((RookMonoidAlgebras.monoid 2).index 3) + X ((RookMonoidAlgebras.monoid 2).index 2) * X ((RookMonoidAlgebras.monoid 2).index 5) + X ((RookMonoidAlgebras.monoid 2).index 3) * X ((RookMonoidAlgebras.monoid 2).index 5) + X ((RookMonoidAlgebras.monoid 2).index 5) ^ 2 := by
  simp only [rookMonoidSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    RookMonoidAlgebras.basis, ListMonoid.basis_repr_mul,
    sum_fin_of_eq (show (RookMonoidAlgebras.monoid 2).elems.length = 7 by decide), Fin.sum_univ_seven]
  simp (config := { decide := true }) [ListMonoid.index]
  ring

example (F : Type*) [Field F] :
    rookMonoidSquaring 2 F ((RookMonoidAlgebras.monoid 2).index 1) =
      X ((RookMonoidAlgebras.monoid 2).index 1) * X ((RookMonoidAlgebras.monoid 2).index 2) + X ((RookMonoidAlgebras.monoid 2).index 1) * X ((RookMonoidAlgebras.monoid 2).index 3) + 2 * X ((RookMonoidAlgebras.monoid 2).index 1) * X ((RookMonoidAlgebras.monoid 2).index 4) + X ((RookMonoidAlgebras.monoid 2).index 2) * X ((RookMonoidAlgebras.monoid 2).index 6) + X ((RookMonoidAlgebras.monoid 2).index 3) * X ((RookMonoidAlgebras.monoid 2).index 6) := by
  simp only [rookMonoidSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    RookMonoidAlgebras.basis, ListMonoid.basis_repr_mul,
    sum_fin_of_eq (show (RookMonoidAlgebras.monoid 2).elems.length = 7 by decide), Fin.sum_univ_seven]
  simp (config := { decide := true }) [ListMonoid.index]
  ring

/-! The anti-involution `e_σ ↦ e_{σ⁻¹}` for `n = 2`, on every basis element. -/

-- [0, 0]⁻¹ = [0, 0]
example (F : Type*) [Field F] :
    rookMonoidAntiInvolution 2 F (RookMonoidAlgebras.basis 2 F ((RookMonoidAlgebras.monoid 2).index 0)) = RookMonoidAlgebras.basis 2 F ((RookMonoidAlgebras.monoid 2).index 0) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [0, 1]⁻¹ = [2, 0]
example (F : Type*) [Field F] :
    rookMonoidAntiInvolution 2 F (RookMonoidAlgebras.basis 2 F ((RookMonoidAlgebras.monoid 2).index 1)) = RookMonoidAlgebras.basis 2 F ((RookMonoidAlgebras.monoid 2).index 5) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [0, 2]⁻¹ = [0, 2]
example (F : Type*) [Field F] :
    rookMonoidAntiInvolution 2 F (RookMonoidAlgebras.basis 2 F ((RookMonoidAlgebras.monoid 2).index 2)) = RookMonoidAlgebras.basis 2 F ((RookMonoidAlgebras.monoid 2).index 2) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [1, 0]⁻¹ = [1, 0]
example (F : Type*) [Field F] :
    rookMonoidAntiInvolution 2 F (RookMonoidAlgebras.basis 2 F ((RookMonoidAlgebras.monoid 2).index 3)) = RookMonoidAlgebras.basis 2 F ((RookMonoidAlgebras.monoid 2).index 3) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [1, 2]⁻¹ = [1, 2]
example (F : Type*) [Field F] :
    rookMonoidAntiInvolution 2 F (RookMonoidAlgebras.basis 2 F ((RookMonoidAlgebras.monoid 2).index 4)) = RookMonoidAlgebras.basis 2 F ((RookMonoidAlgebras.monoid 2).index 4) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [2, 0]⁻¹ = [0, 1]
example (F : Type*) [Field F] :
    rookMonoidAntiInvolution 2 F (RookMonoidAlgebras.basis 2 F ((RookMonoidAlgebras.monoid 2).index 5)) = RookMonoidAlgebras.basis 2 F ((RookMonoidAlgebras.monoid 2).index 1) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [2, 1]⁻¹ = [2, 1]
example (F : Type*) [Field F] :
    rookMonoidAntiInvolution 2 F (RookMonoidAlgebras.basis 2 F ((RookMonoidAlgebras.monoid 2).index 6)) = RookMonoidAlgebras.basis 2 F ((RookMonoidAlgebras.monoid 2).index 6) :=
  basisRelabel_basis _ _ (by decide) (by decide)

/-! The anti-involution `e_σ ↦ e_{σ⁻¹}` for `n = 3`, on selected basis elements. -/

-- [2, 3, 1]⁻¹ = [3, 1, 2]
example (F : Type*) [Field F] :
    rookMonoidAntiInvolution 3 F (RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 26)) = RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 31) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [3, 1, 2]⁻¹ = [2, 3, 1]
example (F : Type*) [Field F] :
    rookMonoidAntiInvolution 3 F (RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 31)) = RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 26) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [0, 3, 1]⁻¹ = [3, 0, 2]
example (F : Type*) [Field F] :
    rookMonoidAntiInvolution 3 F (RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 11)) = RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 29) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [3, 0, 2]⁻¹ = [0, 3, 1]
example (F : Type*) [Field F] :
    rookMonoidAntiInvolution 3 F (RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 29)) = RookMonoidAlgebras.basis 3 F ((RookMonoidAlgebras.monoid 3).index 11) :=
  basisRelabel_basis _ _ (by decide) (by decide)

end Catalogue.Tests.RookMonoidAlgebras
