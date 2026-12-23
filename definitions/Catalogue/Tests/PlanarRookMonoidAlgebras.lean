import Catalogue.PlanarRookMonoidAlgebras

/-! Checks of the planar rook monoid algebra definitions against the records O000289, M000539,
M000877, M000878, and M000913. The elements, their order, the products, and the other values below
were computed outside Lean from the records' text: the order-preserving partial bijections
enumerated by their domains and images, written as words `σ(1) ⋯ σ(n)` with `0` outside the domain
and sorted lexicographically, and composed by `(στ)(x) = σ(τ(x))`. -/

namespace Catalogue.Tests.PlanarRookMonoidAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-! The number of elements is `C(2n, n)`, which is `2, 6, 20` for `n = 1, 2, 3`. -/

example : (PlanarRookMonoidAlgebras.monoid 1).elems.length = 2 := by decide

example : (PlanarRookMonoidAlgebras.monoid 2).elems.length = 6 := by decide

example : (PlanarRookMonoidAlgebras.monoid 3).elems.length = 20 := by decide

/-! The elements for `n = 2`, in the order of the basis. -/

example : (PlanarRookMonoidAlgebras.monoid 2).elems =
    [[0, 0], [0, 1], [0, 2], [1, 0], [1, 2], [2, 0]] := by
  decide

/-! Products of basis elements for `n = 3`. -/

-- [0, 1, 0] * [2, 3, 0] = [1, 0, 0]
example (F : Type*) [Field F] :
    PlanarRookMonoidAlgebras.basis 3 F ((PlanarRookMonoidAlgebras.monoid 3).index 4) * PlanarRookMonoidAlgebras.basis 3 F ((PlanarRookMonoidAlgebras.monoid 3).index 18) =
      PlanarRookMonoidAlgebras.basis 3 F ((PlanarRookMonoidAlgebras.monoid 3).index 10) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [0, 0, 2] * [0, 2, 3] = [0, 0, 2]
example (F : Type*) [Field F] :
    PlanarRookMonoidAlgebras.basis 3 F ((PlanarRookMonoidAlgebras.monoid 3).index 2) * PlanarRookMonoidAlgebras.basis 3 F ((PlanarRookMonoidAlgebras.monoid 3).index 8) =
      PlanarRookMonoidAlgebras.basis 3 F ((PlanarRookMonoidAlgebras.monoid 3).index 2) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [0, 0, 3] * [1, 3, 0] = [0, 3, 0]
example (F : Type*) [Field F] :
    PlanarRookMonoidAlgebras.basis 3 F ((PlanarRookMonoidAlgebras.monoid 3).index 3) * PlanarRookMonoidAlgebras.basis 3 F ((PlanarRookMonoidAlgebras.monoid 3).index 15) =
      PlanarRookMonoidAlgebras.basis 3 F ((PlanarRookMonoidAlgebras.monoid 3).index 9) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [1, 2, 3] * [1, 3, 0] = [1, 3, 0]
example (F : Type*) [Field F] :
    PlanarRookMonoidAlgebras.basis 3 F ((PlanarRookMonoidAlgebras.monoid 3).index 14) * PlanarRookMonoidAlgebras.basis 3 F ((PlanarRookMonoidAlgebras.monoid 3).index 15) =
      PlanarRookMonoidAlgebras.basis 3 F ((PlanarRookMonoidAlgebras.monoid 3).index 15) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [1, 0, 3] * [0, 1, 3] = [0, 1, 3]
example (F : Type*) [Field F] :
    PlanarRookMonoidAlgebras.basis 3 F ((PlanarRookMonoidAlgebras.monoid 3).index 12) * PlanarRookMonoidAlgebras.basis 3 F ((PlanarRookMonoidAlgebras.monoid 3).index 6) =
      PlanarRookMonoidAlgebras.basis 3 F ((PlanarRookMonoidAlgebras.monoid 3).index 6) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [0, 0, 0] * [1, 0, 3] = [0, 0, 0]
example (F : Type*) [Field F] :
    PlanarRookMonoidAlgebras.basis 3 F ((PlanarRookMonoidAlgebras.monoid 3).index 0) * PlanarRookMonoidAlgebras.basis 3 F ((PlanarRookMonoidAlgebras.monoid 3).index 12) =
      PlanarRookMonoidAlgebras.basis 3 F ((PlanarRookMonoidAlgebras.monoid 3).index 0) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [1, 2, 0] * [3, 0, 0] = [0, 0, 0]
example (F : Type*) [Field F] :
    PlanarRookMonoidAlgebras.basis 3 F ((PlanarRookMonoidAlgebras.monoid 3).index 13) * PlanarRookMonoidAlgebras.basis 3 F ((PlanarRookMonoidAlgebras.monoid 3).index 19) =
      PlanarRookMonoidAlgebras.basis 3 F ((PlanarRookMonoidAlgebras.monoid 3).index 0) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [0, 0, 0] * [1, 2, 3] = [0, 0, 0]
example (F : Type*) [Field F] :
    PlanarRookMonoidAlgebras.basis 3 F ((PlanarRookMonoidAlgebras.monoid 3).index 0) * PlanarRookMonoidAlgebras.basis 3 F ((PlanarRookMonoidAlgebras.monoid 3).index 14) =
      PlanarRookMonoidAlgebras.basis 3 F ((PlanarRookMonoidAlgebras.monoid 3).index 0) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [0, 2, 3] * [0, 2, 0] = [0, 2, 0]
example (F : Type*) [Field F] :
    PlanarRookMonoidAlgebras.basis 3 F ((PlanarRookMonoidAlgebras.monoid 3).index 8) * PlanarRookMonoidAlgebras.basis 3 F ((PlanarRookMonoidAlgebras.monoid 3).index 7) =
      PlanarRookMonoidAlgebras.basis 3 F ((PlanarRookMonoidAlgebras.monoid 3).index 7) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [2, 3, 0] * [0, 0, 3] = [0, 0, 0]
example (F : Type*) [Field F] :
    PlanarRookMonoidAlgebras.basis 3 F ((PlanarRookMonoidAlgebras.monoid 3).index 18) * PlanarRookMonoidAlgebras.basis 3 F ((PlanarRookMonoidAlgebras.monoid 3).index 3) =
      PlanarRookMonoidAlgebras.basis 3 F ((PlanarRookMonoidAlgebras.monoid 3).index 0) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [1, 0, 0] * [0, 0, 0] = [0, 0, 0]
example (F : Type*) [Field F] :
    PlanarRookMonoidAlgebras.basis 3 F ((PlanarRookMonoidAlgebras.monoid 3).index 10) * PlanarRookMonoidAlgebras.basis 3 F ((PlanarRookMonoidAlgebras.monoid 3).index 0) =
      PlanarRookMonoidAlgebras.basis 3 F ((PlanarRookMonoidAlgebras.monoid 3).index 0) :=
  ListMonoid.basis_mul_basis _ F (by decide)

example (F : Type*) [Field F] : (1 : PlanarRookMonoidAlgebras 3 F) = PlanarRookMonoidAlgebras.basis 3 F ((PlanarRookMonoidAlgebras.monoid 3).index 14) :=
  ListMonoid.one_eq_basis _ F (by decide)

example (F : Type*) [Field F] :
    planarRookMonoidMultiplication 3 F (PlanarRookMonoidAlgebras.basis 3 F ((PlanarRookMonoidAlgebras.monoid 3).index 4)) (PlanarRookMonoidAlgebras.basis 3 F ((PlanarRookMonoidAlgebras.monoid 3).index 18)) =
      PlanarRookMonoidAlgebras.basis 3 F ((PlanarRookMonoidAlgebras.monoid 3).index 10) := by
  rw [planarRookMonoidMultiplication, LinearMap.mul_apply']
  exact ListMonoid.basis_mul_basis _ F (by decide)

/-! A commutator for `n = 2`: [0, 1] and [0, 2] do not commute. -/

example (F : Type*) [Field F] :
    planarRookMonoidCommutator 2 F (PlanarRookMonoidAlgebras.basis 2 F ((PlanarRookMonoidAlgebras.monoid 2).index 1)) (PlanarRookMonoidAlgebras.basis 2 F ((PlanarRookMonoidAlgebras.monoid 2).index 2)) =
      PlanarRookMonoidAlgebras.basis 2 F ((PlanarRookMonoidAlgebras.monoid 2).index 1) - PlanarRookMonoidAlgebras.basis 2 F ((PlanarRookMonoidAlgebras.monoid 2).index 0) := by
  have h₁ : PlanarRookMonoidAlgebras.basis 2 F ((PlanarRookMonoidAlgebras.monoid 2).index 1) * PlanarRookMonoidAlgebras.basis 2 F ((PlanarRookMonoidAlgebras.monoid 2).index 2) = PlanarRookMonoidAlgebras.basis 2 F ((PlanarRookMonoidAlgebras.monoid 2).index 1) :=
    ListMonoid.basis_mul_basis _ F (by decide)
  have h₂ : PlanarRookMonoidAlgebras.basis 2 F ((PlanarRookMonoidAlgebras.monoid 2).index 2) * PlanarRookMonoidAlgebras.basis 2 F ((PlanarRookMonoidAlgebras.monoid 2).index 1) = PlanarRookMonoidAlgebras.basis 2 F ((PlanarRookMonoidAlgebras.monoid 2).index 0) :=
    ListMonoid.basis_mul_basis _ F (by decide)
  simp [planarRookMonoidCommutator, h₁, h₂]

/-! Squaring for `n = 1`, from the products of the 2 basis elements. -/

example (F : Type*) [Field F] :
    planarRookMonoidSquaring 1 F ((PlanarRookMonoidAlgebras.monoid 1).index 0) =
      X ((PlanarRookMonoidAlgebras.monoid 1).index 0) ^ 2 + 2 * X ((PlanarRookMonoidAlgebras.monoid 1).index 0) * X ((PlanarRookMonoidAlgebras.monoid 1).index 1) := by
  simp only [planarRookMonoidSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    PlanarRookMonoidAlgebras.basis, ListMonoid.basis_repr_mul,
    sum_fin_of_eq (show (PlanarRookMonoidAlgebras.monoid 1).elems.length = 2 by decide), Fin.sum_univ_two]
  simp (config := { decide := true }) [ListMonoid.index]
  ring

example (F : Type*) [Field F] :
    planarRookMonoidSquaring 1 F ((PlanarRookMonoidAlgebras.monoid 1).index 1) =
      X ((PlanarRookMonoidAlgebras.monoid 1).index 1) ^ 2 := by
  simp only [planarRookMonoidSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    PlanarRookMonoidAlgebras.basis, ListMonoid.basis_repr_mul,
    sum_fin_of_eq (show (PlanarRookMonoidAlgebras.monoid 1).elems.length = 2 by decide), Fin.sum_univ_two]
  simp (config := { decide := true }) [ListMonoid.index]
  ring

/-! Squaring for `n = 2`, from the products of the 6 basis elements, in a noncommutative case. -/

example (F : Type*) [Field F] :
    planarRookMonoidSquaring 2 F ((PlanarRookMonoidAlgebras.monoid 2).index 0) =
      X ((PlanarRookMonoidAlgebras.monoid 2).index 0) ^ 2 + 2 * X ((PlanarRookMonoidAlgebras.monoid 2).index 0) * X ((PlanarRookMonoidAlgebras.monoid 2).index 1) + 2 * X ((PlanarRookMonoidAlgebras.monoid 2).index 0) * X ((PlanarRookMonoidAlgebras.monoid 2).index 2) + 2 * X ((PlanarRookMonoidAlgebras.monoid 2).index 0) * X ((PlanarRookMonoidAlgebras.monoid 2).index 3) + 2 * X ((PlanarRookMonoidAlgebras.monoid 2).index 0) * X ((PlanarRookMonoidAlgebras.monoid 2).index 4) + 2 * X ((PlanarRookMonoidAlgebras.monoid 2).index 0) * X ((PlanarRookMonoidAlgebras.monoid 2).index 5) + X ((PlanarRookMonoidAlgebras.monoid 2).index 1) ^ 2 + X ((PlanarRookMonoidAlgebras.monoid 2).index 1) * X ((PlanarRookMonoidAlgebras.monoid 2).index 2) + X ((PlanarRookMonoidAlgebras.monoid 2).index 1) * X ((PlanarRookMonoidAlgebras.monoid 2).index 3) + 2 * X ((PlanarRookMonoidAlgebras.monoid 2).index 2) * X ((PlanarRookMonoidAlgebras.monoid 2).index 3) + X ((PlanarRookMonoidAlgebras.monoid 2).index 2) * X ((PlanarRookMonoidAlgebras.monoid 2).index 5) + X ((PlanarRookMonoidAlgebras.monoid 2).index 3) * X ((PlanarRookMonoidAlgebras.monoid 2).index 5) + X ((PlanarRookMonoidAlgebras.monoid 2).index 5) ^ 2 := by
  simp only [planarRookMonoidSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    PlanarRookMonoidAlgebras.basis, ListMonoid.basis_repr_mul,
    sum_fin_of_eq (show (PlanarRookMonoidAlgebras.monoid 2).elems.length = 6 by decide), Fin.sum_univ_six]
  simp (config := { decide := true }) [ListMonoid.index]
  ring

example (F : Type*) [Field F] :
    planarRookMonoidSquaring 2 F ((PlanarRookMonoidAlgebras.monoid 2).index 1) =
      X ((PlanarRookMonoidAlgebras.monoid 2).index 1) * X ((PlanarRookMonoidAlgebras.monoid 2).index 2) + X ((PlanarRookMonoidAlgebras.monoid 2).index 1) * X ((PlanarRookMonoidAlgebras.monoid 2).index 3) + 2 * X ((PlanarRookMonoidAlgebras.monoid 2).index 1) * X ((PlanarRookMonoidAlgebras.monoid 2).index 4) := by
  simp only [planarRookMonoidSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    PlanarRookMonoidAlgebras.basis, ListMonoid.basis_repr_mul,
    sum_fin_of_eq (show (PlanarRookMonoidAlgebras.monoid 2).elems.length = 6 by decide), Fin.sum_univ_six]
  simp (config := { decide := true }) [ListMonoid.index]
  ring

/-! The anti-involution `e_σ ↦ e_{σ⁻¹}` for `n = 2`, on every basis element. -/

-- [0, 0]⁻¹ = [0, 0]
example (F : Type*) [Field F] :
    planarRookMonoidAntiInvolution 2 F (PlanarRookMonoidAlgebras.basis 2 F ((PlanarRookMonoidAlgebras.monoid 2).index 0)) = PlanarRookMonoidAlgebras.basis 2 F ((PlanarRookMonoidAlgebras.monoid 2).index 0) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [0, 1]⁻¹ = [2, 0]
example (F : Type*) [Field F] :
    planarRookMonoidAntiInvolution 2 F (PlanarRookMonoidAlgebras.basis 2 F ((PlanarRookMonoidAlgebras.monoid 2).index 1)) = PlanarRookMonoidAlgebras.basis 2 F ((PlanarRookMonoidAlgebras.monoid 2).index 5) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [0, 2]⁻¹ = [0, 2]
example (F : Type*) [Field F] :
    planarRookMonoidAntiInvolution 2 F (PlanarRookMonoidAlgebras.basis 2 F ((PlanarRookMonoidAlgebras.monoid 2).index 2)) = PlanarRookMonoidAlgebras.basis 2 F ((PlanarRookMonoidAlgebras.monoid 2).index 2) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [1, 0]⁻¹ = [1, 0]
example (F : Type*) [Field F] :
    planarRookMonoidAntiInvolution 2 F (PlanarRookMonoidAlgebras.basis 2 F ((PlanarRookMonoidAlgebras.monoid 2).index 3)) = PlanarRookMonoidAlgebras.basis 2 F ((PlanarRookMonoidAlgebras.monoid 2).index 3) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [1, 2]⁻¹ = [1, 2]
example (F : Type*) [Field F] :
    planarRookMonoidAntiInvolution 2 F (PlanarRookMonoidAlgebras.basis 2 F ((PlanarRookMonoidAlgebras.monoid 2).index 4)) = PlanarRookMonoidAlgebras.basis 2 F ((PlanarRookMonoidAlgebras.monoid 2).index 4) :=
  basisRelabel_basis _ _ (by decide) (by decide)

-- [2, 0]⁻¹ = [0, 1]
example (F : Type*) [Field F] :
    planarRookMonoidAntiInvolution 2 F (PlanarRookMonoidAlgebras.basis 2 F ((PlanarRookMonoidAlgebras.monoid 2).index 5)) = PlanarRookMonoidAlgebras.basis 2 F ((PlanarRookMonoidAlgebras.monoid 2).index 1) :=
  basisRelabel_basis _ _ (by decide) (by decide)

end Catalogue.Tests.PlanarRookMonoidAlgebras
