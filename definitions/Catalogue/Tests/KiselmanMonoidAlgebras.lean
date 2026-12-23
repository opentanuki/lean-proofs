import Catalogue.KiselmanMonoidAlgebras

/-! Checks of the Kiselman monoid algebra definitions against the records O000297, M000547, M000893,
and M000894. The elements, their order, the products, and the other values below were computed
outside Lean from the records' text: the canonical words of Kudryavtseva and Mazorchuk (every
subword `a_i u a_i` has a letter above and a letter below `i` in `u`), enumerated by depth-first
extension and listed lexicographically, and multiplied by concatenating and applying their deletions
until the word is canonical; the Python model checks the counts `2, 5, 18, 115`, the defining
relations, and associativity for `n ≤ 3`. -/

namespace Catalogue.Tests.KiselmanMonoidAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-! The number of elements is `|K_n|`, which is `2, 5, 18` for `n = 1, 2, 3` (and `115` for `n = 4`). -/

example : (KiselmanMonoidAlgebras.elems 1).length = 2 := by decide

example : (KiselmanMonoidAlgebras.elems 2).length = 5 := by decide

example : (KiselmanMonoidAlgebras.elems 3).length = 18 := by decide

set_option maxRecDepth 100000 in
example : (KiselmanMonoidAlgebras.elems 4).length = 115 := by decide

/-! The elements for `n` = 2, in the order of the basis. -/

example : (KiselmanMonoidAlgebras.elems 2) =
    [[], [1], [1, 2], [2], [2, 1]] := by
  decide

/-! The elements for `n` = 3, in the order of the basis. -/

example : (KiselmanMonoidAlgebras.elems 3) =
    [[], [1], [1, 2], [1, 2, 3], [1, 3], [1, 3, 2], [2], [2, 1], [2, 1, 3], [2, 1, 3, 2], [2, 3], [2, 3, 1], [2, 3, 1, 2], [3], [3, 1], [3, 1, 2], [3, 2], [3, 2, 1]] := by
  decide

/-! Products of basis elements for `n` = 3. -/

-- [1, 3] * [1, 2] = [3, 1, 2]
example (F : Type*) [Field F] :
    KiselmanMonoidAlgebras.basis 3 F ⟨4, by decide⟩ * KiselmanMonoidAlgebras.basis 3 F ⟨2, by decide⟩ =
      KiselmanMonoidAlgebras.basis 3 F ⟨15, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [2, 1, 3] * [1, 2, 3] = [2, 3, 1, 2]
example (F : Type*) [Field F] :
    KiselmanMonoidAlgebras.basis 3 F ⟨8, by decide⟩ * KiselmanMonoidAlgebras.basis 3 F ⟨3, by decide⟩ =
      KiselmanMonoidAlgebras.basis 3 F ⟨12, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [3, 1, 2] * [3, 1] = [3, 2, 1]
example (F : Type*) [Field F] :
    KiselmanMonoidAlgebras.basis 3 F ⟨15, by decide⟩ * KiselmanMonoidAlgebras.basis 3 F ⟨14, by decide⟩ =
      KiselmanMonoidAlgebras.basis 3 F ⟨17, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [3, 1, 2] * [2, 3, 1, 2] = [3, 2, 1]
example (F : Type*) [Field F] :
    KiselmanMonoidAlgebras.basis 3 F ⟨15, by decide⟩ * KiselmanMonoidAlgebras.basis 3 F ⟨12, by decide⟩ =
      KiselmanMonoidAlgebras.basis 3 F ⟨17, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [2] * [1, 2, 3] = [2, 1, 3]
example (F : Type*) [Field F] :
    KiselmanMonoidAlgebras.basis 3 F ⟨6, by decide⟩ * KiselmanMonoidAlgebras.basis 3 F ⟨3, by decide⟩ =
      KiselmanMonoidAlgebras.basis 3 F ⟨8, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [3, 1, 2] * [] = [3, 1, 2]
example (F : Type*) [Field F] :
    KiselmanMonoidAlgebras.basis 3 F ⟨15, by decide⟩ * KiselmanMonoidAlgebras.basis 3 F ⟨0, by decide⟩ =
      KiselmanMonoidAlgebras.basis 3 F ⟨15, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [2, 3, 1, 2] * [3] = [2, 3, 1, 2]
example (F : Type*) [Field F] :
    KiselmanMonoidAlgebras.basis 3 F ⟨12, by decide⟩ * KiselmanMonoidAlgebras.basis 3 F ⟨13, by decide⟩ =
      KiselmanMonoidAlgebras.basis 3 F ⟨12, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [] * [3, 1] = [3, 1]
example (F : Type*) [Field F] :
    KiselmanMonoidAlgebras.basis 3 F ⟨0, by decide⟩ * KiselmanMonoidAlgebras.basis 3 F ⟨14, by decide⟩ =
      KiselmanMonoidAlgebras.basis 3 F ⟨14, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [2, 1, 3] * [2, 1] = [3, 2, 1]
example (F : Type*) [Field F] :
    KiselmanMonoidAlgebras.basis 3 F ⟨8, by decide⟩ * KiselmanMonoidAlgebras.basis 3 F ⟨7, by decide⟩ =
      KiselmanMonoidAlgebras.basis 3 F ⟨17, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [1, 2, 3] * [2, 3] = [1, 3, 2]
example (F : Type*) [Field F] :
    KiselmanMonoidAlgebras.basis 3 F ⟨3, by decide⟩ * KiselmanMonoidAlgebras.basis 3 F ⟨10, by decide⟩ =
      KiselmanMonoidAlgebras.basis 3 F ⟨5, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [] * [] = []
example (F : Type*) [Field F] :
    KiselmanMonoidAlgebras.basis 3 F ⟨0, by decide⟩ * KiselmanMonoidAlgebras.basis 3 F ⟨0, by decide⟩ =
      KiselmanMonoidAlgebras.basis 3 F ⟨0, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

-- [] * [3, 2, 1] = [3, 2, 1]
example (F : Type*) [Field F] :
    KiselmanMonoidAlgebras.basis 3 F ⟨0, by decide⟩ * KiselmanMonoidAlgebras.basis 3 F ⟨17, by decide⟩ =
      KiselmanMonoidAlgebras.basis 3 F ⟨17, by decide⟩ :=
  listMonoidTensor_basis_mul (by decide) (by decide)

example (F : Type*) [Field F] :
    kiselmanMonoidMultiplication 3 F (KiselmanMonoidAlgebras.basis 3 F ⟨4, by decide⟩) (KiselmanMonoidAlgebras.basis 3 F ⟨2, by decide⟩) =
      KiselmanMonoidAlgebras.basis 3 F ⟨15, by decide⟩ := by
  rw [kiselmanMonoidMultiplication, LinearMap.mul_apply']
  exact listMonoidTensor_basis_mul (by decide) (by decide)

/-! A commutator for `n` = 2: [1] and [1, 2] do not commute. -/

example (F : Type*) [Field F] :
    kiselmanMonoidCommutator 2 F (KiselmanMonoidAlgebras.basis 2 F ⟨1, by decide⟩) (KiselmanMonoidAlgebras.basis 2 F ⟨2, by decide⟩) =
      KiselmanMonoidAlgebras.basis 2 F ⟨2, by decide⟩ - KiselmanMonoidAlgebras.basis 2 F ⟨4, by decide⟩ := by
  have h₁ : KiselmanMonoidAlgebras.basis 2 F ⟨1, by decide⟩ * KiselmanMonoidAlgebras.basis 2 F ⟨2, by decide⟩ = KiselmanMonoidAlgebras.basis 2 F ⟨2, by decide⟩ :=
    listMonoidTensor_basis_mul (by decide) (by decide)
  have h₂ : KiselmanMonoidAlgebras.basis 2 F ⟨2, by decide⟩ * KiselmanMonoidAlgebras.basis 2 F ⟨1, by decide⟩ = KiselmanMonoidAlgebras.basis 2 F ⟨4, by decide⟩ :=
    listMonoidTensor_basis_mul (by decide) (by decide)
  rw [kiselmanMonoidCommutator, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.flip_apply,
    LinearMap.mul_apply', LinearMap.mul_apply', h₁, h₂]

/-! Squaring for `n` = 1, from the products of the 2 basis elements. -/

example (F : Type*) [Field F] :
    kiselmanMonoidSquaring 1 F ⟨0, by decide⟩ =
      X (⟨0, by decide⟩ : Fin (KiselmanMonoidAlgebras.elems 1).length) ^ 2 := by
  simp only [kiselmanMonoidSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    KiselmanMonoidAlgebras.basis, StructAlg.basis_repr, StructAlg.basis_mul_basis_apply,
    sum_fin_of_eq (show (KiselmanMonoidAlgebras.elems 1).length = 2 by decide), Fin.sum_univ_two]
  simp (config := { decide := true }) [KiselmanMonoidAlgebras.tensor, listMonoidTensor]
  ring

example (F : Type*) [Field F] :
    kiselmanMonoidSquaring 1 F ⟨1, by decide⟩ =
      2 * X (⟨0, by decide⟩ : Fin (KiselmanMonoidAlgebras.elems 1).length) * X (⟨1, by decide⟩ : Fin (KiselmanMonoidAlgebras.elems 1).length) + X (⟨1, by decide⟩ : Fin (KiselmanMonoidAlgebras.elems 1).length) ^ 2 := by
  simp only [kiselmanMonoidSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    KiselmanMonoidAlgebras.basis, StructAlg.basis_repr, StructAlg.basis_mul_basis_apply,
    sum_fin_of_eq (show (KiselmanMonoidAlgebras.elems 1).length = 2 by decide), Fin.sum_univ_two]
  simp (config := { decide := true }) [KiselmanMonoidAlgebras.tensor, listMonoidTensor]
  ring

/-! Squaring for `n` = 2, from the products of the 5 basis elements, in a noncommutative case. -/

example (F : Type*) [Field F] :
    kiselmanMonoidSquaring 2 F ⟨2, by decide⟩ =
      2 * X (⟨0, by decide⟩ : Fin (KiselmanMonoidAlgebras.elems 2).length) * X (⟨2, by decide⟩ : Fin (KiselmanMonoidAlgebras.elems 2).length) + X (⟨1, by decide⟩ : Fin (KiselmanMonoidAlgebras.elems 2).length) * X (⟨2, by decide⟩ : Fin (KiselmanMonoidAlgebras.elems 2).length) + X (⟨1, by decide⟩ : Fin (KiselmanMonoidAlgebras.elems 2).length) * X (⟨3, by decide⟩ : Fin (KiselmanMonoidAlgebras.elems 2).length) + X (⟨2, by decide⟩ : Fin (KiselmanMonoidAlgebras.elems 2).length) * X (⟨3, by decide⟩ : Fin (KiselmanMonoidAlgebras.elems 2).length) := by
  simp only [kiselmanMonoidSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    KiselmanMonoidAlgebras.basis, StructAlg.basis_repr, StructAlg.basis_mul_basis_apply,
    sum_fin_of_eq (show (KiselmanMonoidAlgebras.elems 2).length = 5 by decide), Fin.sum_univ_five]
  simp (config := { decide := true }) [KiselmanMonoidAlgebras.tensor, listMonoidTensor]
  ring

example (F : Type*) [Field F] :
    kiselmanMonoidSquaring 2 F ⟨4, by decide⟩ =
      2 * X (⟨0, by decide⟩ : Fin (KiselmanMonoidAlgebras.elems 2).length) * X (⟨4, by decide⟩ : Fin (KiselmanMonoidAlgebras.elems 2).length) + X (⟨1, by decide⟩ : Fin (KiselmanMonoidAlgebras.elems 2).length) * X (⟨2, by decide⟩ : Fin (KiselmanMonoidAlgebras.elems 2).length) + X (⟨1, by decide⟩ : Fin (KiselmanMonoidAlgebras.elems 2).length) * X (⟨3, by decide⟩ : Fin (KiselmanMonoidAlgebras.elems 2).length) + 2 * X (⟨1, by decide⟩ : Fin (KiselmanMonoidAlgebras.elems 2).length) * X (⟨4, by decide⟩ : Fin (KiselmanMonoidAlgebras.elems 2).length) + X (⟨2, by decide⟩ : Fin (KiselmanMonoidAlgebras.elems 2).length) ^ 2 + X (⟨2, by decide⟩ : Fin (KiselmanMonoidAlgebras.elems 2).length) * X (⟨3, by decide⟩ : Fin (KiselmanMonoidAlgebras.elems 2).length) + 2 * X (⟨2, by decide⟩ : Fin (KiselmanMonoidAlgebras.elems 2).length) * X (⟨4, by decide⟩ : Fin (KiselmanMonoidAlgebras.elems 2).length) + 2 * X (⟨3, by decide⟩ : Fin (KiselmanMonoidAlgebras.elems 2).length) * X (⟨4, by decide⟩ : Fin (KiselmanMonoidAlgebras.elems 2).length) + X (⟨4, by decide⟩ : Fin (KiselmanMonoidAlgebras.elems 2).length) ^ 2 := by
  simp only [kiselmanMonoidSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    KiselmanMonoidAlgebras.basis, StructAlg.basis_repr, StructAlg.basis_mul_basis_apply,
    sum_fin_of_eq (show (KiselmanMonoidAlgebras.elems 2).length = 5 by decide), Fin.sum_univ_five]
  simp (config := { decide := true }) [KiselmanMonoidAlgebras.tensor, listMonoidTensor]
  ring

end Catalogue.Tests.KiselmanMonoidAlgebras
