import Catalogue.FullTransformationMonoidAlgebras

/-! Checks of the full transformation monoid algebra definitions against the records O000296,
M000546, M000891, and M000892. The elements, their order, the products, and the other values below
were computed outside Lean from the records' text: all maps `f` of `{1, …, n}`, written as words
`f(1) ⋯ f(n)` and sorted lexicographically as the record orders them, and composed by `(g ∘ f)(x) =
g(f(x))`. -/

namespace Catalogue.Tests.FullTransformationMonoidAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-! The number of elements is `n^n`. -/

example : (FullTransformationMonoidAlgebras.monoid 1).elems.length = 1 := by decide

example : (FullTransformationMonoidAlgebras.monoid 2).elems.length = 4 := by decide

example : (FullTransformationMonoidAlgebras.monoid 3).elems.length = 27 := by decide

/-! The elements for `n = 2`, in the order of the basis. -/

example : (FullTransformationMonoidAlgebras.monoid 2).elems =
    [[1, 1], [1, 2], [2, 1], [2, 2]] := by
  decide

/-! Products of basis elements for `n = 3`. -/

-- [1, 2, 2] * [3, 1, 1] = [2, 1, 1]
example (F : Type*) [Field F] :
    FullTransformationMonoidAlgebras.basis 3 F 4 * FullTransformationMonoidAlgebras.basis 3 F 18 =
      FullTransformationMonoidAlgebras.basis 3 F 9 :=
  ListMonoid.basisOfLength_mul _ F _ (by decide)

-- [3, 3, 2] * [3, 3, 1] = [2, 2, 3]
example (F : Type*) [Field F] :
    FullTransformationMonoidAlgebras.basis 3 F 25 * FullTransformationMonoidAlgebras.basis 3 F 24 =
      FullTransformationMonoidAlgebras.basis 3 F 14 :=
  ListMonoid.basisOfLength_mul _ F _ (by decide)

-- [1, 1, 3] * [1, 3, 3] = [1, 3, 3]
example (F : Type*) [Field F] :
    FullTransformationMonoidAlgebras.basis 3 F 2 * FullTransformationMonoidAlgebras.basis 3 F 8 =
      FullTransformationMonoidAlgebras.basis 3 F 8 :=
  ListMonoid.basisOfLength_mul _ F _ (by decide)

-- [1, 2, 1] * [2, 3, 1] = [2, 1, 1]
example (F : Type*) [Field F] :
    FullTransformationMonoidAlgebras.basis 3 F 3 * FullTransformationMonoidAlgebras.basis 3 F 15 =
      FullTransformationMonoidAlgebras.basis 3 F 9 :=
  ListMonoid.basisOfLength_mul _ F _ (by decide)

-- [3, 3, 1] * [2, 2, 3] = [3, 3, 1]
example (F : Type*) [Field F] :
    FullTransformationMonoidAlgebras.basis 3 F 24 * FullTransformationMonoidAlgebras.basis 3 F 14 =
      FullTransformationMonoidAlgebras.basis 3 F 24 :=
  ListMonoid.basisOfLength_mul _ F _ (by decide)

-- [2, 3, 1] * [3, 1, 3] = [1, 2, 1]
example (F : Type*) [Field F] :
    FullTransformationMonoidAlgebras.basis 3 F 15 * FullTransformationMonoidAlgebras.basis 3 F 20 =
      FullTransformationMonoidAlgebras.basis 3 F 3 :=
  ListMonoid.basisOfLength_mul _ F _ (by decide)

-- [2, 2, 1] * [3, 3, 2] = [1, 1, 2]
example (F : Type*) [Field F] :
    FullTransformationMonoidAlgebras.basis 3 F 12 * FullTransformationMonoidAlgebras.basis 3 F 25 =
      FullTransformationMonoidAlgebras.basis 3 F 1 :=
  ListMonoid.basisOfLength_mul _ F _ (by decide)

-- [1, 3, 1] * [1, 2, 1] = [1, 3, 1]
example (F : Type*) [Field F] :
    FullTransformationMonoidAlgebras.basis 3 F 6 * FullTransformationMonoidAlgebras.basis 3 F 3 =
      FullTransformationMonoidAlgebras.basis 3 F 6 :=
  ListMonoid.basisOfLength_mul _ F _ (by decide)

-- [2, 3, 1] * [1, 1, 1] = [2, 2, 2]
example (F : Type*) [Field F] :
    FullTransformationMonoidAlgebras.basis 3 F 15 * FullTransformationMonoidAlgebras.basis 3 F 0 =
      FullTransformationMonoidAlgebras.basis 3 F 13 :=
  ListMonoid.basisOfLength_mul _ F _ (by decide)

-- [3, 3, 3] * [2, 2, 1] = [3, 3, 3]
example (F : Type*) [Field F] :
    FullTransformationMonoidAlgebras.basis 3 F 26 * FullTransformationMonoidAlgebras.basis 3 F 12 =
      FullTransformationMonoidAlgebras.basis 3 F 26 :=
  ListMonoid.basisOfLength_mul _ F _ (by decide)

-- [2, 2, 2] * [3, 1, 2] = [2, 2, 2]
example (F : Type*) [Field F] :
    FullTransformationMonoidAlgebras.basis 3 F 13 * FullTransformationMonoidAlgebras.basis 3 F 19 =
      FullTransformationMonoidAlgebras.basis 3 F 13 :=
  ListMonoid.basisOfLength_mul _ F _ (by decide)

-- [3, 3, 1] * [3, 3, 1] = [1, 1, 3]
example (F : Type*) [Field F] :
    FullTransformationMonoidAlgebras.basis 3 F 24 * FullTransformationMonoidAlgebras.basis 3 F 24 =
      FullTransformationMonoidAlgebras.basis 3 F 2 :=
  ListMonoid.basisOfLength_mul _ F _ (by decide)

example (F : Type*) [Field F] : (1 : FullTransformationMonoidAlgebras 3 F) = FullTransformationMonoidAlgebras.basis 3 F 5 := by
  rw [FullTransformationMonoidAlgebras.basis, ListMonoid.basisOfLength_apply]
  exact ListMonoid.one_eq_basis _ F (by decide)

example (F : Type*) [Field F] :
    fullTransformationMonoidMultiplication 3 F (FullTransformationMonoidAlgebras.basis 3 F 4) (FullTransformationMonoidAlgebras.basis 3 F 18) =
      FullTransformationMonoidAlgebras.basis 3 F 9 := by
  rw [fullTransformationMonoidMultiplication, LinearMap.mul_apply']
  exact ListMonoid.basisOfLength_mul _ F _ (by decide)

/-! A commutator for `n = 2`: [1, 1] and [2, 1] do not commute. -/

example (F : Type*) [Field F] :
    fullTransformationMonoidCommutator 2 F (FullTransformationMonoidAlgebras.basis 2 F 0) (FullTransformationMonoidAlgebras.basis 2 F 2) =
      FullTransformationMonoidAlgebras.basis 2 F 0 - FullTransformationMonoidAlgebras.basis 2 F 3 := by
  have h₁ : FullTransformationMonoidAlgebras.basis 2 F 0 * FullTransformationMonoidAlgebras.basis 2 F 2 = FullTransformationMonoidAlgebras.basis 2 F 0 :=
    ListMonoid.basisOfLength_mul _ F _ (by decide)
  have h₂ : FullTransformationMonoidAlgebras.basis 2 F 2 * FullTransformationMonoidAlgebras.basis 2 F 0 = FullTransformationMonoidAlgebras.basis 2 F 3 :=
    ListMonoid.basisOfLength_mul _ F _ (by decide)
  simp [fullTransformationMonoidCommutator, h₁, h₂]

/-! Squaring for `n = 2`, from the products of the 4 basis elements. -/

example (F : Type*) [Field F] :
    fullTransformationMonoidSquaring 2 F 0 = X (⟨0, by norm_num⟩ : Fin (2 ^ 2)) ^ 2 + 2 * X (⟨0, by norm_num⟩ : Fin (2 ^ 2)) * X (⟨1, by norm_num⟩ : Fin (2 ^ 2)) + X (⟨0, by norm_num⟩ : Fin (2 ^ 2)) * X (⟨2, by norm_num⟩ : Fin (2 ^ 2)) + X (⟨0, by norm_num⟩ : Fin (2 ^ 2)) * X (⟨3, by norm_num⟩ : Fin (2 ^ 2)) + X (⟨2, by norm_num⟩ : Fin (2 ^ 2)) * X (⟨3, by norm_num⟩ : Fin (2 ^ 2)) := by
  simp only [fullTransformationMonoidSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    FullTransformationMonoidAlgebras.basis, ListMonoid.basisOfLength_repr_mul,
    sum_fin_of_eq (show 2 ^ 2 = 4 by norm_num), Fin.sum_univ_four]
  simp (config := { decide := true })
  ring

example (F : Type*) [Field F] :
    fullTransformationMonoidSquaring 2 F 1 = X (⟨1, by norm_num⟩ : Fin (2 ^ 2)) ^ 2 + X (⟨2, by norm_num⟩ : Fin (2 ^ 2)) ^ 2 := by
  simp only [fullTransformationMonoidSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    FullTransformationMonoidAlgebras.basis, ListMonoid.basisOfLength_repr_mul,
    sum_fin_of_eq (show 2 ^ 2 = 4 by norm_num), Fin.sum_univ_four]
  simp (config := { decide := true })
  ring

example (F : Type*) [Field F] :
    fullTransformationMonoidSquaring 2 F 2 = 2 * X (⟨1, by norm_num⟩ : Fin (2 ^ 2)) * X (⟨2, by norm_num⟩ : Fin (2 ^ 2)) := by
  simp only [fullTransformationMonoidSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    FullTransformationMonoidAlgebras.basis, ListMonoid.basisOfLength_repr_mul,
    sum_fin_of_eq (show 2 ^ 2 = 4 by norm_num), Fin.sum_univ_four]
  simp (config := { decide := true })
  ring

example (F : Type*) [Field F] :
    fullTransformationMonoidSquaring 2 F 3 = X (⟨0, by norm_num⟩ : Fin (2 ^ 2)) * X (⟨2, by norm_num⟩ : Fin (2 ^ 2)) + X (⟨0, by norm_num⟩ : Fin (2 ^ 2)) * X (⟨3, by norm_num⟩ : Fin (2 ^ 2)) + 2 * X (⟨1, by norm_num⟩ : Fin (2 ^ 2)) * X (⟨3, by norm_num⟩ : Fin (2 ^ 2)) + X (⟨2, by norm_num⟩ : Fin (2 ^ 2)) * X (⟨3, by norm_num⟩ : Fin (2 ^ 2)) + X (⟨3, by norm_num⟩ : Fin (2 ^ 2)) ^ 2 := by
  simp only [fullTransformationMonoidSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    FullTransformationMonoidAlgebras.basis, ListMonoid.basisOfLength_repr_mul,
    sum_fin_of_eq (show 2 ^ 2 = 4 by norm_num), Fin.sum_univ_four]
  simp (config := { decide := true })
  ring

end Catalogue.Tests.FullTransformationMonoidAlgebras
