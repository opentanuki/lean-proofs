import Catalogue.FreeLeftRegularBandAlgebras

/-! Checks of the free left regular band algebra definitions against the records O000294, M000544,
M000887, and M000888. The elements, their order, the products, and the other values below were
computed outside Lean from the records' text: all words in `1, …, n` without a repeated letter,
ordered by length and then lexicographically, multiplied by concatenating and deleting the letters
that already occurred. -/

namespace Catalogue.Tests.FreeLeftRegularBandAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-! The number of elements is `∑_{j ≤ n} n!/(n - j)!`, which is `2, 5, 16` for `n = 1, 2, 3`. -/

example : (FreeLeftRegularBandAlgebras.monoid 1).elems.length = 2 := by decide

example : (FreeLeftRegularBandAlgebras.monoid 2).elems.length = 5 := by decide

example : (FreeLeftRegularBandAlgebras.monoid 3).elems.length = 16 := by decide

/-! The elements for `n = 2`, in the order of the basis. -/

example : (FreeLeftRegularBandAlgebras.monoid 2).elems =
    [[], [1], [2], [1, 2], [2, 1]] := by
  decide

/-! Products of basis elements for `n = 3`. -/

-- [1, 2] * [2] = [1, 2]
example (F : Type*) [Field F] :
    FreeLeftRegularBandAlgebras.basis 3 F ((FreeLeftRegularBandAlgebras.monoid 3).index 4) * FreeLeftRegularBandAlgebras.basis 3 F ((FreeLeftRegularBandAlgebras.monoid 3).index 2) =
      FreeLeftRegularBandAlgebras.basis 3 F ((FreeLeftRegularBandAlgebras.monoid 3).index 4) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [3, 1] * [3] = [3, 1]
example (F : Type*) [Field F] :
    FreeLeftRegularBandAlgebras.basis 3 F ((FreeLeftRegularBandAlgebras.monoid 3).index 8) * FreeLeftRegularBandAlgebras.basis 3 F ((FreeLeftRegularBandAlgebras.monoid 3).index 3) =
      FreeLeftRegularBandAlgebras.basis 3 F ((FreeLeftRegularBandAlgebras.monoid 3).index 8) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [3, 2, 1] * [3, 1, 2] = [3, 2, 1]
example (F : Type*) [Field F] :
    FreeLeftRegularBandAlgebras.basis 3 F ((FreeLeftRegularBandAlgebras.monoid 3).index 15) * FreeLeftRegularBandAlgebras.basis 3 F ((FreeLeftRegularBandAlgebras.monoid 3).index 14) =
      FreeLeftRegularBandAlgebras.basis 3 F ((FreeLeftRegularBandAlgebras.monoid 3).index 15) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [3, 2, 1] * [2, 1, 3] = [3, 2, 1]
example (F : Type*) [Field F] :
    FreeLeftRegularBandAlgebras.basis 3 F ((FreeLeftRegularBandAlgebras.monoid 3).index 15) * FreeLeftRegularBandAlgebras.basis 3 F ((FreeLeftRegularBandAlgebras.monoid 3).index 12) =
      FreeLeftRegularBandAlgebras.basis 3 F ((FreeLeftRegularBandAlgebras.monoid 3).index 15) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [2, 1] * [3] = [2, 1, 3]
example (F : Type*) [Field F] :
    FreeLeftRegularBandAlgebras.basis 3 F ((FreeLeftRegularBandAlgebras.monoid 3).index 6) * FreeLeftRegularBandAlgebras.basis 3 F ((FreeLeftRegularBandAlgebras.monoid 3).index 3) =
      FreeLeftRegularBandAlgebras.basis 3 F ((FreeLeftRegularBandAlgebras.monoid 3).index 12) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [3, 2, 1] * [] = [3, 2, 1]
example (F : Type*) [Field F] :
    FreeLeftRegularBandAlgebras.basis 3 F ((FreeLeftRegularBandAlgebras.monoid 3).index 15) * FreeLeftRegularBandAlgebras.basis 3 F ((FreeLeftRegularBandAlgebras.monoid 3).index 0) =
      FreeLeftRegularBandAlgebras.basis 3 F ((FreeLeftRegularBandAlgebras.monoid 3).index 15) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [2, 1, 3] * [2, 3, 1] = [2, 1, 3]
example (F : Type*) [Field F] :
    FreeLeftRegularBandAlgebras.basis 3 F ((FreeLeftRegularBandAlgebras.monoid 3).index 12) * FreeLeftRegularBandAlgebras.basis 3 F ((FreeLeftRegularBandAlgebras.monoid 3).index 13) =
      FreeLeftRegularBandAlgebras.basis 3 F ((FreeLeftRegularBandAlgebras.monoid 3).index 12) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [] * [3, 1, 2] = [3, 1, 2]
example (F : Type*) [Field F] :
    FreeLeftRegularBandAlgebras.basis 3 F ((FreeLeftRegularBandAlgebras.monoid 3).index 0) * FreeLeftRegularBandAlgebras.basis 3 F ((FreeLeftRegularBandAlgebras.monoid 3).index 14) =
      FreeLeftRegularBandAlgebras.basis 3 F ((FreeLeftRegularBandAlgebras.monoid 3).index 14) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [3, 1] * [2, 3] = [3, 1, 2]
example (F : Type*) [Field F] :
    FreeLeftRegularBandAlgebras.basis 3 F ((FreeLeftRegularBandAlgebras.monoid 3).index 8) * FreeLeftRegularBandAlgebras.basis 3 F ((FreeLeftRegularBandAlgebras.monoid 3).index 7) =
      FreeLeftRegularBandAlgebras.basis 3 F ((FreeLeftRegularBandAlgebras.monoid 3).index 14) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [3] * [1, 2, 3] = [3, 1, 2]
example (F : Type*) [Field F] :
    FreeLeftRegularBandAlgebras.basis 3 F ((FreeLeftRegularBandAlgebras.monoid 3).index 3) * FreeLeftRegularBandAlgebras.basis 3 F ((FreeLeftRegularBandAlgebras.monoid 3).index 10) =
      FreeLeftRegularBandAlgebras.basis 3 F ((FreeLeftRegularBandAlgebras.monoid 3).index 14) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [] * [] = []
example (F : Type*) [Field F] :
    FreeLeftRegularBandAlgebras.basis 3 F ((FreeLeftRegularBandAlgebras.monoid 3).index 0) * FreeLeftRegularBandAlgebras.basis 3 F ((FreeLeftRegularBandAlgebras.monoid 3).index 0) =
      FreeLeftRegularBandAlgebras.basis 3 F ((FreeLeftRegularBandAlgebras.monoid 3).index 0) :=
  ListMonoid.basis_mul_basis _ F (by decide)

example (F : Type*) [Field F] : (1 : FreeLeftRegularBandAlgebras 3 F) = FreeLeftRegularBandAlgebras.basis 3 F ((FreeLeftRegularBandAlgebras.monoid 3).index 0) :=
  ListMonoid.one_eq_basis _ F (by decide)

example (F : Type*) [Field F] :
    freeLeftRegularBandMultiplication 3 F (FreeLeftRegularBandAlgebras.basis 3 F ((FreeLeftRegularBandAlgebras.monoid 3).index 4)) (FreeLeftRegularBandAlgebras.basis 3 F ((FreeLeftRegularBandAlgebras.monoid 3).index 2)) =
      FreeLeftRegularBandAlgebras.basis 3 F ((FreeLeftRegularBandAlgebras.monoid 3).index 4) := by
  rw [freeLeftRegularBandMultiplication, LinearMap.mul_apply']
  exact ListMonoid.basis_mul_basis _ F (by decide)

/-! A commutator for `n = 2`: [1] and [2] do not commute. -/

example (F : Type*) [Field F] :
    freeLeftRegularBandCommutator 2 F (FreeLeftRegularBandAlgebras.basis 2 F ((FreeLeftRegularBandAlgebras.monoid 2).index 1)) (FreeLeftRegularBandAlgebras.basis 2 F ((FreeLeftRegularBandAlgebras.monoid 2).index 2)) =
      FreeLeftRegularBandAlgebras.basis 2 F ((FreeLeftRegularBandAlgebras.monoid 2).index 3) - FreeLeftRegularBandAlgebras.basis 2 F ((FreeLeftRegularBandAlgebras.monoid 2).index 4) := by
  have h₁ : FreeLeftRegularBandAlgebras.basis 2 F ((FreeLeftRegularBandAlgebras.monoid 2).index 1) * FreeLeftRegularBandAlgebras.basis 2 F ((FreeLeftRegularBandAlgebras.monoid 2).index 2) = FreeLeftRegularBandAlgebras.basis 2 F ((FreeLeftRegularBandAlgebras.monoid 2).index 3) :=
    ListMonoid.basis_mul_basis _ F (by decide)
  have h₂ : FreeLeftRegularBandAlgebras.basis 2 F ((FreeLeftRegularBandAlgebras.monoid 2).index 2) * FreeLeftRegularBandAlgebras.basis 2 F ((FreeLeftRegularBandAlgebras.monoid 2).index 1) = FreeLeftRegularBandAlgebras.basis 2 F ((FreeLeftRegularBandAlgebras.monoid 2).index 4) :=
    ListMonoid.basis_mul_basis _ F (by decide)
  simp [freeLeftRegularBandCommutator, h₁, h₂]

/-! Squaring for `n = 1`, from the products of the 2 basis elements. -/

example (F : Type*) [Field F] :
    freeLeftRegularBandSquaring 1 F ((FreeLeftRegularBandAlgebras.monoid 1).index 0) =
      X ((FreeLeftRegularBandAlgebras.monoid 1).index 0) ^ 2 := by
  simp only [freeLeftRegularBandSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    FreeLeftRegularBandAlgebras.basis, ListMonoid.basis_repr_mul,
    sum_fin_of_eq (show (FreeLeftRegularBandAlgebras.monoid 1).elems.length = 2 by decide), Fin.sum_univ_two]
  simp (config := { decide := true }) [ListMonoid.index]
  ring

example (F : Type*) [Field F] :
    freeLeftRegularBandSquaring 1 F ((FreeLeftRegularBandAlgebras.monoid 1).index 1) =
      2 * X ((FreeLeftRegularBandAlgebras.monoid 1).index 0) * X ((FreeLeftRegularBandAlgebras.monoid 1).index 1) + X ((FreeLeftRegularBandAlgebras.monoid 1).index 1) ^ 2 := by
  simp only [freeLeftRegularBandSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    FreeLeftRegularBandAlgebras.basis, ListMonoid.basis_repr_mul,
    sum_fin_of_eq (show (FreeLeftRegularBandAlgebras.monoid 1).elems.length = 2 by decide), Fin.sum_univ_two]
  simp (config := { decide := true }) [ListMonoid.index]
  ring

/-! Squaring for `n = 2`, from the products of the 5 basis elements, in a noncommutative case. -/

example (F : Type*) [Field F] :
    freeLeftRegularBandSquaring 2 F ((FreeLeftRegularBandAlgebras.monoid 2).index 3) =
      2 * X ((FreeLeftRegularBandAlgebras.monoid 2).index 0) * X ((FreeLeftRegularBandAlgebras.monoid 2).index 3) + X ((FreeLeftRegularBandAlgebras.monoid 2).index 1) * X ((FreeLeftRegularBandAlgebras.monoid 2).index 2) + 2 * X ((FreeLeftRegularBandAlgebras.monoid 2).index 1) * X ((FreeLeftRegularBandAlgebras.monoid 2).index 3) + X ((FreeLeftRegularBandAlgebras.monoid 2).index 1) * X ((FreeLeftRegularBandAlgebras.monoid 2).index 4) + X ((FreeLeftRegularBandAlgebras.monoid 2).index 2) * X ((FreeLeftRegularBandAlgebras.monoid 2).index 3) + X ((FreeLeftRegularBandAlgebras.monoid 2).index 3) ^ 2 + X ((FreeLeftRegularBandAlgebras.monoid 2).index 3) * X ((FreeLeftRegularBandAlgebras.monoid 2).index 4) := by
  simp only [freeLeftRegularBandSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    FreeLeftRegularBandAlgebras.basis, ListMonoid.basis_repr_mul,
    sum_fin_of_eq (show (FreeLeftRegularBandAlgebras.monoid 2).elems.length = 5 by decide), Fin.sum_univ_five]
  simp (config := { decide := true }) [ListMonoid.index]
  ring

example (F : Type*) [Field F] :
    freeLeftRegularBandSquaring 2 F ((FreeLeftRegularBandAlgebras.monoid 2).index 4) =
      2 * X ((FreeLeftRegularBandAlgebras.monoid 2).index 0) * X ((FreeLeftRegularBandAlgebras.monoid 2).index 4) + X ((FreeLeftRegularBandAlgebras.monoid 2).index 1) * X ((FreeLeftRegularBandAlgebras.monoid 2).index 2) + X ((FreeLeftRegularBandAlgebras.monoid 2).index 1) * X ((FreeLeftRegularBandAlgebras.monoid 2).index 4) + X ((FreeLeftRegularBandAlgebras.monoid 2).index 2) * X ((FreeLeftRegularBandAlgebras.monoid 2).index 3) + 2 * X ((FreeLeftRegularBandAlgebras.monoid 2).index 2) * X ((FreeLeftRegularBandAlgebras.monoid 2).index 4) + X ((FreeLeftRegularBandAlgebras.monoid 2).index 3) * X ((FreeLeftRegularBandAlgebras.monoid 2).index 4) + X ((FreeLeftRegularBandAlgebras.monoid 2).index 4) ^ 2 := by
  simp only [freeLeftRegularBandSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    FreeLeftRegularBandAlgebras.basis, ListMonoid.basis_repr_mul,
    sum_fin_of_eq (show (FreeLeftRegularBandAlgebras.monoid 2).elems.length = 5 by decide), Fin.sum_univ_five]
  simp (config := { decide := true }) [ListMonoid.index]
  ring

end Catalogue.Tests.FreeLeftRegularBandAlgebras
