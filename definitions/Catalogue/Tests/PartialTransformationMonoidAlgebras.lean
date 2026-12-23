import Catalogue.PartialTransformationMonoidAlgebras

/-! Checks of the partial transformation monoid algebra definitions against the records O000295,
M000545, M000889, and M000890, for `PT_n` (`ordered = false`) and `PO_n` (`ordered = true`). The
elements, their order, the products, and the other values below were computed outside Lean from the
records' text: all partial maps of `{1, …, n}`, written as words `f(1) ⋯ f(n)` with `0` outside the
domain, for `PO_n` those whose defined values increase weakly, sorted lexicographically, and
composed by `(gf)(x) = g(f(x))`. -/

namespace Catalogue.Tests.PartialTransformationMonoidAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-! ### The monoid PT_n (`ordered = false`) -/

/-! The number of elements is `(n + 1)^n`. -/

example : (PartialTransformationMonoidAlgebras.monoid 1 false).elems.length = 2 := by decide

example : (PartialTransformationMonoidAlgebras.monoid 2 false).elems.length = 9 := by decide

example : (PartialTransformationMonoidAlgebras.monoid 3 false).elems.length = 64 := by decide

/-! The elements for `n = 2`, in the order of the basis. -/

example : (PartialTransformationMonoidAlgebras.monoid 2 false).elems =
    [[0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [2, 0], [2, 1], [2, 2]] := by
  decide

/-! Products of basis elements for `n = 3`. -/

-- [0, 1, 3] * [0, 2, 3] = [0, 1, 3]
example (F : Type*) [Field F] :
    PartialTransformationMonoidAlgebras.basis 3 false F ((PartialTransformationMonoidAlgebras.monoid 3 false).index 7) * PartialTransformationMonoidAlgebras.basis 3 false F ((PartialTransformationMonoidAlgebras.monoid 3 false).index 11) =
      PartialTransformationMonoidAlgebras.basis 3 false F ((PartialTransformationMonoidAlgebras.monoid 3 false).index 7) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [0, 2, 2] * [2, 3, 2] = [2, 2, 2]
example (F : Type*) [Field F] :
    PartialTransformationMonoidAlgebras.basis 3 false F ((PartialTransformationMonoidAlgebras.monoid 3 false).index 10) * PartialTransformationMonoidAlgebras.basis 3 false F ((PartialTransformationMonoidAlgebras.monoid 3 false).index 46) =
      PartialTransformationMonoidAlgebras.basis 3 false F ((PartialTransformationMonoidAlgebras.monoid 3 false).index 42) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [1, 1, 1] * [2, 1, 3] = [1, 1, 1]
example (F : Type*) [Field F] :
    PartialTransformationMonoidAlgebras.basis 3 false F ((PartialTransformationMonoidAlgebras.monoid 3 false).index 21) * PartialTransformationMonoidAlgebras.basis 3 false F ((PartialTransformationMonoidAlgebras.monoid 3 false).index 39) =
      PartialTransformationMonoidAlgebras.basis 3 false F ((PartialTransformationMonoidAlgebras.monoid 3 false).index 21) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [2, 0, 0] * [1, 2, 3] = [2, 0, 0]
example (F : Type*) [Field F] :
    PartialTransformationMonoidAlgebras.basis 3 false F ((PartialTransformationMonoidAlgebras.monoid 3 false).index 32) * PartialTransformationMonoidAlgebras.basis 3 false F ((PartialTransformationMonoidAlgebras.monoid 3 false).index 27) =
      PartialTransformationMonoidAlgebras.basis 3 false F ((PartialTransformationMonoidAlgebras.monoid 3 false).index 32) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [0, 1, 0] * [1, 1, 0] = [0, 0, 0]
example (F : Type*) [Field F] :
    PartialTransformationMonoidAlgebras.basis 3 false F ((PartialTransformationMonoidAlgebras.monoid 3 false).index 4) * PartialTransformationMonoidAlgebras.basis 3 false F ((PartialTransformationMonoidAlgebras.monoid 3 false).index 20) =
      PartialTransformationMonoidAlgebras.basis 3 false F ((PartialTransformationMonoidAlgebras.monoid 3 false).index 0) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [3, 1, 3] * [3, 0, 2] = [3, 0, 1]
example (F : Type*) [Field F] :
    PartialTransformationMonoidAlgebras.basis 3 false F ((PartialTransformationMonoidAlgebras.monoid 3 false).index 55) * PartialTransformationMonoidAlgebras.basis 3 false F ((PartialTransformationMonoidAlgebras.monoid 3 false).index 50) =
      PartialTransformationMonoidAlgebras.basis 3 false F ((PartialTransformationMonoidAlgebras.monoid 3 false).index 49) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [2, 3, 3] * [3, 2, 0] = [3, 3, 0]
example (F : Type*) [Field F] :
    PartialTransformationMonoidAlgebras.basis 3 false F ((PartialTransformationMonoidAlgebras.monoid 3 false).index 47) * PartialTransformationMonoidAlgebras.basis 3 false F ((PartialTransformationMonoidAlgebras.monoid 3 false).index 56) =
      PartialTransformationMonoidAlgebras.basis 3 false F ((PartialTransformationMonoidAlgebras.monoid 3 false).index 60) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [2, 0, 2] * [0, 1, 0] = [0, 2, 0]
example (F : Type*) [Field F] :
    PartialTransformationMonoidAlgebras.basis 3 false F ((PartialTransformationMonoidAlgebras.monoid 3 false).index 34) * PartialTransformationMonoidAlgebras.basis 3 false F ((PartialTransformationMonoidAlgebras.monoid 3 false).index 4) =
      PartialTransformationMonoidAlgebras.basis 3 false F ((PartialTransformationMonoidAlgebras.monoid 3 false).index 8) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [0, 0, 3] * [2, 3, 2] = [0, 3, 0]
example (F : Type*) [Field F] :
    PartialTransformationMonoidAlgebras.basis 3 false F ((PartialTransformationMonoidAlgebras.monoid 3 false).index 3) * PartialTransformationMonoidAlgebras.basis 3 false F ((PartialTransformationMonoidAlgebras.monoid 3 false).index 46) =
      PartialTransformationMonoidAlgebras.basis 3 false F ((PartialTransformationMonoidAlgebras.monoid 3 false).index 12) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [3, 2, 3] * [2, 2, 0] = [2, 2, 0]
example (F : Type*) [Field F] :
    PartialTransformationMonoidAlgebras.basis 3 false F ((PartialTransformationMonoidAlgebras.monoid 3 false).index 59) * PartialTransformationMonoidAlgebras.basis 3 false F ((PartialTransformationMonoidAlgebras.monoid 3 false).index 40) =
      PartialTransformationMonoidAlgebras.basis 3 false F ((PartialTransformationMonoidAlgebras.monoid 3 false).index 40) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [3, 0, 0] * [3, 1, 2] = [0, 3, 0]
example (F : Type*) [Field F] :
    PartialTransformationMonoidAlgebras.basis 3 false F ((PartialTransformationMonoidAlgebras.monoid 3 false).index 48) * PartialTransformationMonoidAlgebras.basis 3 false F ((PartialTransformationMonoidAlgebras.monoid 3 false).index 54) =
      PartialTransformationMonoidAlgebras.basis 3 false F ((PartialTransformationMonoidAlgebras.monoid 3 false).index 12) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [1, 1, 1] * [1, 1, 2] = [1, 1, 1]
example (F : Type*) [Field F] :
    PartialTransformationMonoidAlgebras.basis 3 false F ((PartialTransformationMonoidAlgebras.monoid 3 false).index 21) * PartialTransformationMonoidAlgebras.basis 3 false F ((PartialTransformationMonoidAlgebras.monoid 3 false).index 22) =
      PartialTransformationMonoidAlgebras.basis 3 false F ((PartialTransformationMonoidAlgebras.monoid 3 false).index 21) :=
  ListMonoid.basis_mul_basis _ F (by decide)

example (F : Type*) [Field F] : (1 : PartialTransformationMonoidAlgebras 3 false F) = PartialTransformationMonoidAlgebras.basis 3 false F ((PartialTransformationMonoidAlgebras.monoid 3 false).index 27) :=
  ListMonoid.one_eq_basis _ F (by decide)

example (F : Type*) [Field F] :
    partialTransformationMonoidMultiplication 3 false F (PartialTransformationMonoidAlgebras.basis 3 false F ((PartialTransformationMonoidAlgebras.monoid 3 false).index 7)) (PartialTransformationMonoidAlgebras.basis 3 false F ((PartialTransformationMonoidAlgebras.monoid 3 false).index 11)) =
      PartialTransformationMonoidAlgebras.basis 3 false F ((PartialTransformationMonoidAlgebras.monoid 3 false).index 7) := by
  rw [partialTransformationMonoidMultiplication, LinearMap.mul_apply']
  exact ListMonoid.basis_mul_basis _ F (by decide)

/-! A commutator for `n = 2`: [0, 1] and [0, 2] do not commute. -/

example (F : Type*) [Field F] :
    partialTransformationMonoidCommutator 2 false F (PartialTransformationMonoidAlgebras.basis 2 false F ((PartialTransformationMonoidAlgebras.monoid 2 false).index 1)) (PartialTransformationMonoidAlgebras.basis 2 false F ((PartialTransformationMonoidAlgebras.monoid 2 false).index 2)) =
      PartialTransformationMonoidAlgebras.basis 2 false F ((PartialTransformationMonoidAlgebras.monoid 2 false).index 1) - PartialTransformationMonoidAlgebras.basis 2 false F ((PartialTransformationMonoidAlgebras.monoid 2 false).index 0) := by
  have h₁ : PartialTransformationMonoidAlgebras.basis 2 false F ((PartialTransformationMonoidAlgebras.monoid 2 false).index 1) * PartialTransformationMonoidAlgebras.basis 2 false F ((PartialTransformationMonoidAlgebras.monoid 2 false).index 2) = PartialTransformationMonoidAlgebras.basis 2 false F ((PartialTransformationMonoidAlgebras.monoid 2 false).index 1) :=
    ListMonoid.basis_mul_basis _ F (by decide)
  have h₂ : PartialTransformationMonoidAlgebras.basis 2 false F ((PartialTransformationMonoidAlgebras.monoid 2 false).index 2) * PartialTransformationMonoidAlgebras.basis 2 false F ((PartialTransformationMonoidAlgebras.monoid 2 false).index 1) = PartialTransformationMonoidAlgebras.basis 2 false F ((PartialTransformationMonoidAlgebras.monoid 2 false).index 0) :=
    ListMonoid.basis_mul_basis _ F (by decide)
  simp [partialTransformationMonoidCommutator, h₁, h₂]

/-! Squaring for `n = 1`, from the products of the 2 basis elements. -/

example (F : Type*) [Field F] :
    partialTransformationMonoidSquaring 1 false F ((PartialTransformationMonoidAlgebras.monoid 1 false).index 0) =
      X ((PartialTransformationMonoidAlgebras.monoid 1 false).index 0) ^ 2 + 2 * X ((PartialTransformationMonoidAlgebras.monoid 1 false).index 0) * X ((PartialTransformationMonoidAlgebras.monoid 1 false).index 1) := by
  simp only [partialTransformationMonoidSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    PartialTransformationMonoidAlgebras.basis, ListMonoid.basis_repr_mul,
    sum_fin_of_eq (show (PartialTransformationMonoidAlgebras.monoid 1 false).elems.length = 2 by decide), Fin.sum_univ_two]
  simp (config := { decide := true }) [ListMonoid.index]
  ring

example (F : Type*) [Field F] :
    partialTransformationMonoidSquaring 1 false F ((PartialTransformationMonoidAlgebras.monoid 1 false).index 1) =
      X ((PartialTransformationMonoidAlgebras.monoid 1 false).index 1) ^ 2 := by
  simp only [partialTransformationMonoidSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    PartialTransformationMonoidAlgebras.basis, ListMonoid.basis_repr_mul,
    sum_fin_of_eq (show (PartialTransformationMonoidAlgebras.monoid 1 false).elems.length = 2 by decide), Fin.sum_univ_two]
  simp (config := { decide := true }) [ListMonoid.index]
  ring

/-! Squaring for `n = 2`, from the products of the 9 basis elements, in a noncommutative case. -/

example (F : Type*) [Field F] :
    partialTransformationMonoidSquaring 2 false F ((PartialTransformationMonoidAlgebras.monoid 2 false).index 0) =
      X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 0) ^ 2 + 2 * X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 0) * X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 1) + 2 * X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 0) * X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 2) + 2 * X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 0) * X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 3) + 2 * X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 0) * X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 4) + 2 * X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 0) * X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 5) + 2 * X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 0) * X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 6) + 2 * X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 0) * X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 7) + 2 * X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 0) * X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 8) + X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 1) ^ 2 + X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 1) * X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 2) + X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 1) * X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 3) + X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 1) * X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 4) + 2 * X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 2) * X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 3) + X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 2) * X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 4) + X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 2) * X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 6) + X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 3) * X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 6) + X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 3) * X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 8) + X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 6) ^ 2 + X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 6) * X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 8) := by
  simp only [partialTransformationMonoidSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    PartialTransformationMonoidAlgebras.basis, ListMonoid.basis_repr_mul,
    sum_fin_of_eq (show (PartialTransformationMonoidAlgebras.monoid 2 false).elems.length = 9 by decide), Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp (config := { decide := true }) [ListMonoid.index]
  ring

example (F : Type*) [Field F] :
    partialTransformationMonoidSquaring 2 false F ((PartialTransformationMonoidAlgebras.monoid 2 false).index 1) =
      X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 1) * X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 2) + X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 1) * X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 3) + X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 1) * X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 4) + 2 * X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 1) * X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 5) + X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 2) * X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 4) + X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 2) * X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 7) + X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 3) * X ((PartialTransformationMonoidAlgebras.monoid 2 false).index 7) := by
  simp only [partialTransformationMonoidSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    PartialTransformationMonoidAlgebras.basis, ListMonoid.basis_repr_mul,
    sum_fin_of_eq (show (PartialTransformationMonoidAlgebras.monoid 2 false).elems.length = 9 by decide), Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp (config := { decide := true }) [ListMonoid.index]
  ring


/-! ### The monoid PO_n (`ordered = true`) -/

/-! The number of elements is the number of order-preserving partial maps, `2, 8, 38, 192` for `n = 1, 2, 3, 4`. -/

example : (PartialTransformationMonoidAlgebras.monoid 1 true).elems.length = 2 := by decide

example : (PartialTransformationMonoidAlgebras.monoid 2 true).elems.length = 8 := by decide

example : (PartialTransformationMonoidAlgebras.monoid 3 true).elems.length = 38 := by decide

/-! The elements for `n = 2`, in the order of the basis. -/

example : (PartialTransformationMonoidAlgebras.monoid 2 true).elems =
    [[0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [2, 0], [2, 2]] := by
  decide

/-! Products of basis elements for `n = 3`. -/

-- [1, 0, 2] * [3, 3, 3] = [2, 2, 2]
example (F : Type*) [Field F] :
    PartialTransformationMonoidAlgebras.basis 3 true F ((PartialTransformationMonoidAlgebras.monoid 3 true).index 15) * PartialTransformationMonoidAlgebras.basis 3 true F ((PartialTransformationMonoidAlgebras.monoid 3 true).index 37) =
      PartialTransformationMonoidAlgebras.basis 3 true F ((PartialTransformationMonoidAlgebras.monoid 3 true).index 30) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [3, 0, 0] * [0, 2, 0] = [0, 0, 0]
example (F : Type*) [Field F] :
    PartialTransformationMonoidAlgebras.basis 3 true F ((PartialTransformationMonoidAlgebras.monoid 3 true).index 34) * PartialTransformationMonoidAlgebras.basis 3 true F ((PartialTransformationMonoidAlgebras.monoid 3 true).index 8) =
      PartialTransformationMonoidAlgebras.basis 3 true F ((PartialTransformationMonoidAlgebras.monoid 3 true).index 0) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [1, 2, 3] * [2, 2, 2] = [2, 2, 2]
example (F : Type*) [Field F] :
    PartialTransformationMonoidAlgebras.basis 3 true F ((PartialTransformationMonoidAlgebras.monoid 3 true).index 23) * PartialTransformationMonoidAlgebras.basis 3 true F ((PartialTransformationMonoidAlgebras.monoid 3 true).index 30) =
      PartialTransformationMonoidAlgebras.basis 3 true F ((PartialTransformationMonoidAlgebras.monoid 3 true).index 30) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [3, 3, 3] * [0, 1, 0] = [0, 3, 0]
example (F : Type*) [Field F] :
    PartialTransformationMonoidAlgebras.basis 3 true F ((PartialTransformationMonoidAlgebras.monoid 3 true).index 37) * PartialTransformationMonoidAlgebras.basis 3 true F ((PartialTransformationMonoidAlgebras.monoid 3 true).index 4) =
      PartialTransformationMonoidAlgebras.basis 3 true F ((PartialTransformationMonoidAlgebras.monoid 3 true).index 11) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [0, 0, 0] * [2, 2, 2] = [0, 0, 0]
example (F : Type*) [Field F] :
    PartialTransformationMonoidAlgebras.basis 3 true F ((PartialTransformationMonoidAlgebras.monoid 3 true).index 0) * PartialTransformationMonoidAlgebras.basis 3 true F ((PartialTransformationMonoidAlgebras.monoid 3 true).index 30) =
      PartialTransformationMonoidAlgebras.basis 3 true F ((PartialTransformationMonoidAlgebras.monoid 3 true).index 0) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [1, 0, 3] * [3, 0, 3] = [3, 0, 3]
example (F : Type*) [Field F] :
    PartialTransformationMonoidAlgebras.basis 3 true F ((PartialTransformationMonoidAlgebras.monoid 3 true).index 16) * PartialTransformationMonoidAlgebras.basis 3 true F ((PartialTransformationMonoidAlgebras.monoid 3 true).index 35) =
      PartialTransformationMonoidAlgebras.basis 3 true F ((PartialTransformationMonoidAlgebras.monoid 3 true).index 35) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [1, 0, 1] * [0, 3, 3] = [0, 1, 1]
example (F : Type*) [Field F] :
    PartialTransformationMonoidAlgebras.basis 3 true F ((PartialTransformationMonoidAlgebras.monoid 3 true).index 14) * PartialTransformationMonoidAlgebras.basis 3 true F ((PartialTransformationMonoidAlgebras.monoid 3 true).index 12) =
      PartialTransformationMonoidAlgebras.basis 3 true F ((PartialTransformationMonoidAlgebras.monoid 3 true).index 5) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [2, 2, 2] * [3, 0, 0] = [2, 0, 0]
example (F : Type*) [Field F] :
    PartialTransformationMonoidAlgebras.basis 3 true F ((PartialTransformationMonoidAlgebras.monoid 3 true).index 30) * PartialTransformationMonoidAlgebras.basis 3 true F ((PartialTransformationMonoidAlgebras.monoid 3 true).index 34) =
      PartialTransformationMonoidAlgebras.basis 3 true F ((PartialTransformationMonoidAlgebras.monoid 3 true).index 26) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [3, 0, 3] * [2, 2, 2] = [0, 0, 0]
example (F : Type*) [Field F] :
    PartialTransformationMonoidAlgebras.basis 3 true F ((PartialTransformationMonoidAlgebras.monoid 3 true).index 35) * PartialTransformationMonoidAlgebras.basis 3 true F ((PartialTransformationMonoidAlgebras.monoid 3 true).index 30) =
      PartialTransformationMonoidAlgebras.basis 3 true F ((PartialTransformationMonoidAlgebras.monoid 3 true).index 0) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [1, 3, 3] * [0, 2, 2] = [0, 3, 3]
example (F : Type*) [Field F] :
    PartialTransformationMonoidAlgebras.basis 3 true F ((PartialTransformationMonoidAlgebras.monoid 3 true).index 25) * PartialTransformationMonoidAlgebras.basis 3 true F ((PartialTransformationMonoidAlgebras.monoid 3 true).index 9) =
      PartialTransformationMonoidAlgebras.basis 3 true F ((PartialTransformationMonoidAlgebras.monoid 3 true).index 12) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [1, 0, 1] * [0, 2, 2] = [0, 0, 0]
example (F : Type*) [Field F] :
    PartialTransformationMonoidAlgebras.basis 3 true F ((PartialTransformationMonoidAlgebras.monoid 3 true).index 14) * PartialTransformationMonoidAlgebras.basis 3 true F ((PartialTransformationMonoidAlgebras.monoid 3 true).index 9) =
      PartialTransformationMonoidAlgebras.basis 3 true F ((PartialTransformationMonoidAlgebras.monoid 3 true).index 0) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [2, 3, 3] * [1, 3, 0] = [2, 3, 0]
example (F : Type*) [Field F] :
    PartialTransformationMonoidAlgebras.basis 3 true F ((PartialTransformationMonoidAlgebras.monoid 3 true).index 33) * PartialTransformationMonoidAlgebras.basis 3 true F ((PartialTransformationMonoidAlgebras.monoid 3 true).index 24) =
      PartialTransformationMonoidAlgebras.basis 3 true F ((PartialTransformationMonoidAlgebras.monoid 3 true).index 32) :=
  ListMonoid.basis_mul_basis _ F (by decide)

example (F : Type*) [Field F] : (1 : PartialTransformationMonoidAlgebras 3 true F) = PartialTransformationMonoidAlgebras.basis 3 true F ((PartialTransformationMonoidAlgebras.monoid 3 true).index 23) :=
  ListMonoid.one_eq_basis _ F (by decide)

example (F : Type*) [Field F] :
    partialTransformationMonoidMultiplication 3 true F (PartialTransformationMonoidAlgebras.basis 3 true F ((PartialTransformationMonoidAlgebras.monoid 3 true).index 15)) (PartialTransformationMonoidAlgebras.basis 3 true F ((PartialTransformationMonoidAlgebras.monoid 3 true).index 37)) =
      PartialTransformationMonoidAlgebras.basis 3 true F ((PartialTransformationMonoidAlgebras.monoid 3 true).index 30) := by
  rw [partialTransformationMonoidMultiplication, LinearMap.mul_apply']
  exact ListMonoid.basis_mul_basis _ F (by decide)

/-! A commutator for `n = 2`: [0, 1] and [0, 2] do not commute. -/

example (F : Type*) [Field F] :
    partialTransformationMonoidCommutator 2 true F (PartialTransformationMonoidAlgebras.basis 2 true F ((PartialTransformationMonoidAlgebras.monoid 2 true).index 1)) (PartialTransformationMonoidAlgebras.basis 2 true F ((PartialTransformationMonoidAlgebras.monoid 2 true).index 2)) =
      PartialTransformationMonoidAlgebras.basis 2 true F ((PartialTransformationMonoidAlgebras.monoid 2 true).index 1) - PartialTransformationMonoidAlgebras.basis 2 true F ((PartialTransformationMonoidAlgebras.monoid 2 true).index 0) := by
  have h₁ : PartialTransformationMonoidAlgebras.basis 2 true F ((PartialTransformationMonoidAlgebras.monoid 2 true).index 1) * PartialTransformationMonoidAlgebras.basis 2 true F ((PartialTransformationMonoidAlgebras.monoid 2 true).index 2) = PartialTransformationMonoidAlgebras.basis 2 true F ((PartialTransformationMonoidAlgebras.monoid 2 true).index 1) :=
    ListMonoid.basis_mul_basis _ F (by decide)
  have h₂ : PartialTransformationMonoidAlgebras.basis 2 true F ((PartialTransformationMonoidAlgebras.monoid 2 true).index 2) * PartialTransformationMonoidAlgebras.basis 2 true F ((PartialTransformationMonoidAlgebras.monoid 2 true).index 1) = PartialTransformationMonoidAlgebras.basis 2 true F ((PartialTransformationMonoidAlgebras.monoid 2 true).index 0) :=
    ListMonoid.basis_mul_basis _ F (by decide)
  simp [partialTransformationMonoidCommutator, h₁, h₂]

/-! Squaring for `n = 1`, from the products of the 2 basis elements. -/

example (F : Type*) [Field F] :
    partialTransformationMonoidSquaring 1 true F ((PartialTransformationMonoidAlgebras.monoid 1 true).index 0) =
      X ((PartialTransformationMonoidAlgebras.monoid 1 true).index 0) ^ 2 + 2 * X ((PartialTransformationMonoidAlgebras.monoid 1 true).index 0) * X ((PartialTransformationMonoidAlgebras.monoid 1 true).index 1) := by
  simp only [partialTransformationMonoidSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    PartialTransformationMonoidAlgebras.basis, ListMonoid.basis_repr_mul,
    sum_fin_of_eq (show (PartialTransformationMonoidAlgebras.monoid 1 true).elems.length = 2 by decide), Fin.sum_univ_two]
  simp (config := { decide := true }) [ListMonoid.index]
  ring

example (F : Type*) [Field F] :
    partialTransformationMonoidSquaring 1 true F ((PartialTransformationMonoidAlgebras.monoid 1 true).index 1) =
      X ((PartialTransformationMonoidAlgebras.monoid 1 true).index 1) ^ 2 := by
  simp only [partialTransformationMonoidSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    PartialTransformationMonoidAlgebras.basis, ListMonoid.basis_repr_mul,
    sum_fin_of_eq (show (PartialTransformationMonoidAlgebras.monoid 1 true).elems.length = 2 by decide), Fin.sum_univ_two]
  simp (config := { decide := true }) [ListMonoid.index]
  ring

/-! Squaring for `n = 2`, from the products of the 8 basis elements, in a noncommutative case. -/

example (F : Type*) [Field F] :
    partialTransformationMonoidSquaring 2 true F ((PartialTransformationMonoidAlgebras.monoid 2 true).index 0) =
      X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 0) ^ 2 + 2 * X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 0) * X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 1) + 2 * X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 0) * X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 2) + 2 * X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 0) * X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 3) + 2 * X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 0) * X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 4) + 2 * X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 0) * X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 5) + 2 * X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 0) * X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 6) + 2 * X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 0) * X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 7) + X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 1) ^ 2 + X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 1) * X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 2) + X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 1) * X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 3) + X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 1) * X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 4) + 2 * X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 2) * X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 3) + X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 2) * X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 4) + X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 2) * X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 6) + X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 3) * X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 6) + X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 3) * X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 7) + X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 6) ^ 2 + X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 6) * X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 7) := by
  simp only [partialTransformationMonoidSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    PartialTransformationMonoidAlgebras.basis, ListMonoid.basis_repr_mul,
    sum_fin_of_eq (show (PartialTransformationMonoidAlgebras.monoid 2 true).elems.length = 8 by decide), Fin.sum_univ_eight]
  simp (config := { decide := true }) [ListMonoid.index]
  ring

example (F : Type*) [Field F] :
    partialTransformationMonoidSquaring 2 true F ((PartialTransformationMonoidAlgebras.monoid 2 true).index 1) =
      X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 1) * X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 2) + X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 1) * X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 3) + X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 1) * X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 4) + 2 * X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 1) * X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 5) + X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 2) * X ((PartialTransformationMonoidAlgebras.monoid 2 true).index 4) := by
  simp only [partialTransformationMonoidSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    PartialTransformationMonoidAlgebras.basis, ListMonoid.basis_repr_mul,
    sum_fin_of_eq (show (PartialTransformationMonoidAlgebras.monoid 2 true).elems.length = 8 by decide), Fin.sum_univ_eight]
  simp (config := { decide := true }) [ListMonoid.index]
  ring

end Catalogue.Tests.PartialTransformationMonoidAlgebras
