import Catalogue.CatalanMonoidAlgebras

/-! Checks of the Catalan monoid algebra definitions against the records O000287, M000537, M000873,
and M000874. The elements, their order, the products, and the other values below were computed
outside Lean from the records' text: all maps `f` of `{1, …, n}` with `f(i) ≤ f(j)` for `i ≤ j` and
`i ≤ f(i)`, written as words `f(1) ⋯ f(n)` and sorted lexicographically, and composed by `(f ∘ g)(x)
= f(g(x))`. -/

namespace Catalogue.Tests.CatalanMonoidAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-! The number of elements is the Catalan number, `1, 2, 5, 14` for `n = 1, 2, 3, 4`. -/

example : (CatalanMonoidAlgebras.monoid 1).elems.length = 1 := by decide

example : (CatalanMonoidAlgebras.monoid 2).elems.length = 2 := by decide

example : (CatalanMonoidAlgebras.monoid 3).elems.length = 5 := by decide

example : (CatalanMonoidAlgebras.monoid 4).elems.length = 14 := by decide

/-! The elements for `n = 3`, in the order of the basis. -/

example : (CatalanMonoidAlgebras.monoid 3).elems =
    [[1, 2, 3], [1, 3, 3], [2, 2, 3], [2, 3, 3], [3, 3, 3]] := by
  decide

/-! Products of basis elements for `n = 4`. -/

-- [1, 3, 3, 4] * [2, 4, 4, 4] = [3, 4, 4, 4]
example (F : Type*) [Field F] :
    CatalanMonoidAlgebras.basis 4 F ((CatalanMonoidAlgebras.monoid 4).index 2) * CatalanMonoidAlgebras.basis 4 F ((CatalanMonoidAlgebras.monoid 4).index 9) =
      CatalanMonoidAlgebras.basis 4 F ((CatalanMonoidAlgebras.monoid 4).index 12) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [4, 4, 4, 4] * [3, 4, 4, 4] = [4, 4, 4, 4]
example (F : Type*) [Field F] :
    CatalanMonoidAlgebras.basis 4 F ((CatalanMonoidAlgebras.monoid 4).index 13) * CatalanMonoidAlgebras.basis 4 F ((CatalanMonoidAlgebras.monoid 4).index 12) =
      CatalanMonoidAlgebras.basis 4 F ((CatalanMonoidAlgebras.monoid 4).index 13) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [3, 4, 4, 4] * [1, 2, 4, 4] = [3, 4, 4, 4]
example (F : Type*) [Field F] :
    CatalanMonoidAlgebras.basis 4 F ((CatalanMonoidAlgebras.monoid 4).index 12) * CatalanMonoidAlgebras.basis 4 F ((CatalanMonoidAlgebras.monoid 4).index 1) =
      CatalanMonoidAlgebras.basis 4 F ((CatalanMonoidAlgebras.monoid 4).index 12) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [1, 4, 4, 4] * [1, 2, 4, 4] = [1, 4, 4, 4]
example (F : Type*) [Field F] :
    CatalanMonoidAlgebras.basis 4 F ((CatalanMonoidAlgebras.monoid 4).index 4) * CatalanMonoidAlgebras.basis 4 F ((CatalanMonoidAlgebras.monoid 4).index 1) =
      CatalanMonoidAlgebras.basis 4 F ((CatalanMonoidAlgebras.monoid 4).index 4) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [2, 3, 3, 4] * [3, 4, 4, 4] = [3, 4, 4, 4]
example (F : Type*) [Field F] :
    CatalanMonoidAlgebras.basis 4 F ((CatalanMonoidAlgebras.monoid 4).index 7) * CatalanMonoidAlgebras.basis 4 F ((CatalanMonoidAlgebras.monoid 4).index 12) =
      CatalanMonoidAlgebras.basis 4 F ((CatalanMonoidAlgebras.monoid 4).index 12) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [2, 3, 3, 4] * [2, 3, 3, 4] = [3, 3, 3, 4]
example (F : Type*) [Field F] :
    CatalanMonoidAlgebras.basis 4 F ((CatalanMonoidAlgebras.monoid 4).index 7) * CatalanMonoidAlgebras.basis 4 F ((CatalanMonoidAlgebras.monoid 4).index 7) =
      CatalanMonoidAlgebras.basis 4 F ((CatalanMonoidAlgebras.monoid 4).index 10) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [3, 3, 3, 4] * [2, 2, 4, 4] = [3, 3, 4, 4]
example (F : Type*) [Field F] :
    CatalanMonoidAlgebras.basis 4 F ((CatalanMonoidAlgebras.monoid 4).index 10) * CatalanMonoidAlgebras.basis 4 F ((CatalanMonoidAlgebras.monoid 4).index 6) =
      CatalanMonoidAlgebras.basis 4 F ((CatalanMonoidAlgebras.monoid 4).index 11) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [3, 4, 4, 4] * [1, 3, 4, 4] = [3, 4, 4, 4]
example (F : Type*) [Field F] :
    CatalanMonoidAlgebras.basis 4 F ((CatalanMonoidAlgebras.monoid 4).index 12) * CatalanMonoidAlgebras.basis 4 F ((CatalanMonoidAlgebras.monoid 4).index 3) =
      CatalanMonoidAlgebras.basis 4 F ((CatalanMonoidAlgebras.monoid 4).index 12) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [1, 2, 4, 4] * [2, 3, 3, 4] = [2, 4, 4, 4]
example (F : Type*) [Field F] :
    CatalanMonoidAlgebras.basis 4 F ((CatalanMonoidAlgebras.monoid 4).index 1) * CatalanMonoidAlgebras.basis 4 F ((CatalanMonoidAlgebras.monoid 4).index 7) =
      CatalanMonoidAlgebras.basis 4 F ((CatalanMonoidAlgebras.monoid 4).index 9) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [1, 2, 3, 4] * [4, 4, 4, 4] = [4, 4, 4, 4]
example (F : Type*) [Field F] :
    CatalanMonoidAlgebras.basis 4 F ((CatalanMonoidAlgebras.monoid 4).index 0) * CatalanMonoidAlgebras.basis 4 F ((CatalanMonoidAlgebras.monoid 4).index 13) =
      CatalanMonoidAlgebras.basis 4 F ((CatalanMonoidAlgebras.monoid 4).index 13) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [2, 2, 4, 4] * [2, 2, 4, 4] = [2, 2, 4, 4]
example (F : Type*) [Field F] :
    CatalanMonoidAlgebras.basis 4 F ((CatalanMonoidAlgebras.monoid 4).index 6) * CatalanMonoidAlgebras.basis 4 F ((CatalanMonoidAlgebras.monoid 4).index 6) =
      CatalanMonoidAlgebras.basis 4 F ((CatalanMonoidAlgebras.monoid 4).index 6) :=
  ListMonoid.basis_mul_basis _ F (by decide)

-- [2, 4, 4, 4] * [3, 4, 4, 4] = [4, 4, 4, 4]
example (F : Type*) [Field F] :
    CatalanMonoidAlgebras.basis 4 F ((CatalanMonoidAlgebras.monoid 4).index 9) * CatalanMonoidAlgebras.basis 4 F ((CatalanMonoidAlgebras.monoid 4).index 12) =
      CatalanMonoidAlgebras.basis 4 F ((CatalanMonoidAlgebras.monoid 4).index 13) :=
  ListMonoid.basis_mul_basis _ F (by decide)

example (F : Type*) [Field F] : (1 : CatalanMonoidAlgebras 4 F) = CatalanMonoidAlgebras.basis 4 F ((CatalanMonoidAlgebras.monoid 4).index 0) :=
  ListMonoid.one_eq_basis _ F (by decide)

example (F : Type*) [Field F] :
    catalanMonoidMultiplication 4 F (CatalanMonoidAlgebras.basis 4 F ((CatalanMonoidAlgebras.monoid 4).index 2)) (CatalanMonoidAlgebras.basis 4 F ((CatalanMonoidAlgebras.monoid 4).index 9)) =
      CatalanMonoidAlgebras.basis 4 F ((CatalanMonoidAlgebras.monoid 4).index 12) := by
  rw [catalanMonoidMultiplication, LinearMap.mul_apply']
  exact ListMonoid.basis_mul_basis _ F (by decide)

/-! A commutator for `n = 3`: [1, 3, 3] and [2, 2, 3] do not commute. -/

example (F : Type*) [Field F] :
    catalanMonoidCommutator 3 F (CatalanMonoidAlgebras.basis 3 F ((CatalanMonoidAlgebras.monoid 3).index 1)) (CatalanMonoidAlgebras.basis 3 F ((CatalanMonoidAlgebras.monoid 3).index 2)) =
      CatalanMonoidAlgebras.basis 3 F ((CatalanMonoidAlgebras.monoid 3).index 4) - CatalanMonoidAlgebras.basis 3 F ((CatalanMonoidAlgebras.monoid 3).index 3) := by
  have h₁ : CatalanMonoidAlgebras.basis 3 F ((CatalanMonoidAlgebras.monoid 3).index 1) * CatalanMonoidAlgebras.basis 3 F ((CatalanMonoidAlgebras.monoid 3).index 2) = CatalanMonoidAlgebras.basis 3 F ((CatalanMonoidAlgebras.monoid 3).index 4) :=
    ListMonoid.basis_mul_basis _ F (by decide)
  have h₂ : CatalanMonoidAlgebras.basis 3 F ((CatalanMonoidAlgebras.monoid 3).index 2) * CatalanMonoidAlgebras.basis 3 F ((CatalanMonoidAlgebras.monoid 3).index 1) = CatalanMonoidAlgebras.basis 3 F ((CatalanMonoidAlgebras.monoid 3).index 3) :=
    ListMonoid.basis_mul_basis _ F (by decide)
  simp [catalanMonoidCommutator, h₁, h₂]

/-! Squaring for `n = 2`, from the products of the 2 basis elements. -/

example (F : Type*) [Field F] :
    catalanMonoidSquaring 2 F ((CatalanMonoidAlgebras.monoid 2).index 0) =
      X ((CatalanMonoidAlgebras.monoid 2).index 0) ^ 2 := by
  simp only [catalanMonoidSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    CatalanMonoidAlgebras.basis, ListMonoid.basis_repr_mul,
    sum_fin_of_eq (show (CatalanMonoidAlgebras.monoid 2).elems.length = 2 by decide), Fin.sum_univ_two]
  simp (config := { decide := true }) [ListMonoid.index]
  ring

example (F : Type*) [Field F] :
    catalanMonoidSquaring 2 F ((CatalanMonoidAlgebras.monoid 2).index 1) =
      2 * X ((CatalanMonoidAlgebras.monoid 2).index 0) * X ((CatalanMonoidAlgebras.monoid 2).index 1) + X ((CatalanMonoidAlgebras.monoid 2).index 1) ^ 2 := by
  simp only [catalanMonoidSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    CatalanMonoidAlgebras.basis, ListMonoid.basis_repr_mul,
    sum_fin_of_eq (show (CatalanMonoidAlgebras.monoid 2).elems.length = 2 by decide), Fin.sum_univ_two]
  simp (config := { decide := true }) [ListMonoid.index]
  ring

/-! Squaring for `n = 3`, from the products of the 5 basis elements, in a noncommutative case. -/

example (F : Type*) [Field F] :
    catalanMonoidSquaring 3 F ((CatalanMonoidAlgebras.monoid 3).index 3) =
      2 * X ((CatalanMonoidAlgebras.monoid 3).index 0) * X ((CatalanMonoidAlgebras.monoid 3).index 3) + X ((CatalanMonoidAlgebras.monoid 3).index 1) * X ((CatalanMonoidAlgebras.monoid 3).index 2) + X ((CatalanMonoidAlgebras.monoid 3).index 1) * X ((CatalanMonoidAlgebras.monoid 3).index 3) + X ((CatalanMonoidAlgebras.monoid 3).index 2) * X ((CatalanMonoidAlgebras.monoid 3).index 3) := by
  simp only [catalanMonoidSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    CatalanMonoidAlgebras.basis, ListMonoid.basis_repr_mul,
    sum_fin_of_eq (show (CatalanMonoidAlgebras.monoid 3).elems.length = 5 by decide), Fin.sum_univ_five]
  simp (config := { decide := true }) [ListMonoid.index]
  ring

example (F : Type*) [Field F] :
    catalanMonoidSquaring 3 F ((CatalanMonoidAlgebras.monoid 3).index 4) =
      2 * X ((CatalanMonoidAlgebras.monoid 3).index 0) * X ((CatalanMonoidAlgebras.monoid 3).index 4) + X ((CatalanMonoidAlgebras.monoid 3).index 1) * X ((CatalanMonoidAlgebras.monoid 3).index 2) + X ((CatalanMonoidAlgebras.monoid 3).index 1) * X ((CatalanMonoidAlgebras.monoid 3).index 3) + 2 * X ((CatalanMonoidAlgebras.monoid 3).index 1) * X ((CatalanMonoidAlgebras.monoid 3).index 4) + X ((CatalanMonoidAlgebras.monoid 3).index 2) * X ((CatalanMonoidAlgebras.monoid 3).index 3) + 2 * X ((CatalanMonoidAlgebras.monoid 3).index 2) * X ((CatalanMonoidAlgebras.monoid 3).index 4) + X ((CatalanMonoidAlgebras.monoid 3).index 3) ^ 2 + 2 * X ((CatalanMonoidAlgebras.monoid 3).index 3) * X ((CatalanMonoidAlgebras.monoid 3).index 4) + X ((CatalanMonoidAlgebras.monoid 3).index 4) ^ 2 := by
  simp only [catalanMonoidSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    CatalanMonoidAlgebras.basis, ListMonoid.basis_repr_mul,
    sum_fin_of_eq (show (CatalanMonoidAlgebras.monoid 3).elems.length = 5 by decide), Fin.sum_univ_five]
  simp (config := { decide := true }) [ListMonoid.index]
  ring

end Catalogue.Tests.CatalanMonoidAlgebras
