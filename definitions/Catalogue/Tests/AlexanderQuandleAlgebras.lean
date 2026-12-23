import Catalogue.AlexanderQuandleAlgebras
import Catalogue.Tests.Support.LeibnizNilpotent
import Mathlib.Algebra.Field.ZMod

/-! Checks of the definitions of the Alexander quandle algebras against the records O000281,
M000531, M000860, M000861, and M000862, with values computed outside Lean from the record's products
`e_x e_y = e_{x * y}`, `x * y = φ(x) + (id - φ)(y)`: the quandle operations of `Alex(ℤ/5, 2)` and of
the dihedral quandle `Alex(ℤ/3, -id)`, the structure constants, a product and a commutator over the
field with seven elements, an associator of the dihedral quandle algebra, and the squaring
polynomials of both quandle algebras. -/

namespace Catalogue.Tests.AlexanderQuandleAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-- The field with seven elements. -/
instance : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-- The automorphism `x ↦ 2x` of `ℤ/5`. -/
def φ : ZMod 5 ≃+ ZMod 5 where
  toFun x := 2 * x
  invFun x := 3 * x
  left_inv x := by revert x; decide
  right_inv x := by revert x; decide
  map_add' x y := by ring

/-- The listing of `ℤ/5` by its values `0, …, 4`. -/
def e5 : ZMod 5 ≃ Fin 5 := Equiv.refl (Fin 5)

/-- The listing of `ℤ/3` by its values `0, 1, 2`. -/
def e3 : ZMod 3 ≃ Fin 3 := Equiv.refl (Fin 3)

/-- The operation of `Alex(ℤ/5, 2)`, `x * y = 2x - y`: the entry `(x, y)` of the table is `x * y`.
-/
example : ∀ x y : ZMod 5, AlexanderQuandle.val φ (AlexanderQuandle.mk φ x * AlexanderQuandle.mk φ y) =
    ([[0, 4, 3, 2, 1], [2, 1, 0, 4, 3], [4, 3, 2, 1, 0], [1, 0, 4, 3, 2], [3, 2, 1, 0, 4]].getD x.val []).getD y.val 0 := by
  decide

/-- The operation of the dihedral quandle `Alex(ℤ/3, -id)`, `x * y = 2y - x`. -/
example : ∀ x y : ZMod 3,
    AlexanderQuandle.val (AddEquiv.neg (ZMod 3))
      (AlexanderQuandle.mk (AddEquiv.neg (ZMod 3)) x * AlexanderQuandle.mk (AddEquiv.neg (ZMod 3)) y) =
    ([[0, 2, 1], [2, 1, 0], [1, 0, 2]].getD x.val []).getD y.val 0 := by
  decide

/-- The structure constants of `F[Alex(ℤ/5, 2)]` in the basis listed by `e5`. -/
example (F : Type*) [Field F] : ∀ i j k : Fin 5,
    structureTensor (AlexanderQuandleAlgebras.basis (ZMod 5) φ F e5) i j k =
      if k = ([[0, 4, 3, 2, 1], [2, 1, 0, 4, 3], [4, 3, 2, 1, 0], [1, 0, 4, 3, 2], [3, 2, 1, 0, 4]].getD i.val []).getD j.val 0 then 1 else 0 := by
  intro i j k
  rw [AlexanderQuandleAlgebras.structureTensor_basis]
  congr 1
  revert i j k
  decide

/-- A product in `𝔽_7[Alex(ℤ/5, 2)]`. -/
example : ∀ k, (AlexanderQuandleAlgebras.basis (ZMod 5) φ (ZMod 7) e5).repr
    (alexanderQuandleMultiplication (ZMod 5) φ (ZMod 7)
      ((AlexanderQuandleAlgebras.basis (ZMod 5) φ (ZMod 7) e5).equivFun.symm ![1, 2, 3, 4, 5])
      ((AlexanderQuandleAlgebras.basis (ZMod 5) φ (ZMod 7) e5).equivFun.symm ![3, 1, 4, 1, 6])) k =
      ![3, 1, 6, 3, 2] k := by
  intro k
  rw [alexanderQuandleMultiplication, LinearMap.mul_apply', repr_mul]
  simp only [AlexanderQuandleAlgebras.structureTensor_basis, repr_equivFun_symm]
  revert k
  decide

/-- A commutator in `𝔽_7[Alex(ℤ/5, 2)]`. -/
example : ∀ k, (AlexanderQuandleAlgebras.basis (ZMod 5) φ (ZMod 7) e5).repr
    (alexanderQuandleCommutator (ZMod 5) φ (ZMod 7)
      ((AlexanderQuandleAlgebras.basis (ZMod 5) φ (ZMod 7) e5).equivFun.symm ![1, 2, 3, 4, 5])
      ((AlexanderQuandleAlgebras.basis (ZMod 5) φ (ZMod 7) e5).equivFun.symm ![3, 1, 4, 1, 6])) k =
      ![0, 5, 6, 6, 4] k := by
  intro k
  rw [alexanderQuandleCommutator, commutatorMap_apply, map_sub, Finsupp.sub_apply, repr_mul,
    repr_mul]
  simp only [AlexanderQuandleAlgebras.structureTensor_basis, repr_equivFun_symm]
  revert k
  decide

/-- An associator in `𝔽_7[Alex(ℤ/3, -id)]`, which is not associative. -/
example : ∀ k, (AlexanderQuandleAlgebras.basis (ZMod 3) (AddEquiv.neg (ZMod 3)) (ZMod 7) e3).repr
    (alexanderQuandleAssociator (ZMod 3) (AddEquiv.neg (ZMod 3)) (ZMod 7)
      ((AlexanderQuandleAlgebras.basis (ZMod 3) (AddEquiv.neg (ZMod 3)) (ZMod 7) e3).equivFun.symm
        ![1, 2, 3])
      ((AlexanderQuandleAlgebras.basis (ZMod 3) (AddEquiv.neg (ZMod 3)) (ZMod 7) e3).equivFun.symm
        ![3, 1, 4])
      ((AlexanderQuandleAlgebras.basis (ZMod 3) (AddEquiv.neg (ZMod 3)) (ZMod 7) e3).equivFun.symm
        ![2, 6, 1])) k =
      ![6, 5, 3] k := by
  intro k
  rw [alexanderQuandleAssociator, associatorMap_apply, map_sub, Finsupp.sub_apply, repr_mul,
    repr_mul]
  simp only [repr_mul, AlexanderQuandleAlgebras.structureTensor_basis, repr_equivFun_symm]
  revert k
  decide

/-- Squaring in `F[Alex(ℤ/3, -id)]` in the basis listed by `e3`. -/
example (F : Type*) [Field F] : alexanderQuandleSquaring (ZMod 3) (AddEquiv.neg (ZMod 3)) F e3 =
    ![X 0 ^ 2 + 2 * X 1 * X 2, 2 * X 0 * X 2 + X 1 ^ 2, 2 * X 0 * X 1 + X 2 ^ 2] := by
  funext k
  have h : ∀ i j : Fin 3, bilinearTensor (AlexanderQuandleAlgebras.basis (ZMod 3) (AddEquiv.neg (ZMod 3)) F e3)
      (AlexanderQuandleAlgebras.basis (ZMod 3) (AddEquiv.neg (ZMod 3)) F e3)
      (AlexanderQuandleAlgebras.basis (ZMod 3) (AddEquiv.neg (ZMod 3)) F e3)
      (LinearMap.mul F _) i j k = if (k : ℕ) = ([[0, 2, 1], [2, 1, 0], [1, 0, 2]].getD i.val []).getD j.val 0 then 1 else 0 := by
    intro i j
    show structureTensor _ i j k = _
    rw [AlexanderQuandleAlgebras.structureTensor_basis]
    congr 1
    revert i j k
    decide
  simp only [alexanderQuandleSquaring, diagonalPolynomial, h]
  fin_cases k <;> simp [Fin.sum_univ_succ] <;> ring
/-- Squaring in `F[Alex(ℤ/5, 2)]` in the basis listed by `e5`. -/
example (F : Type*) [Field F] : alexanderQuandleSquaring (ZMod 5) φ F e5 =
    ![X 0 ^ 2 + X 1 * X 2 + X 1 * X 3 + X 2 * X 4 + X 3 * X 4, X 0 * X 3 + X 0 * X 4 + X 1 ^ 2 + X 2 * X 3 + X 2 * X 4, X 0 * X 1 + X 0 * X 3 + X 1 * X 4 + X 2 ^ 2 + X 3 * X 4, X 0 * X 2 + X 0 * X 4 + X 1 * X 2 + X 1 * X 4 + X 3 ^ 2, X 0 * X 1 + X 0 * X 2 + X 1 * X 3 + X 2 * X 3 + X 4 ^ 2] := by
  funext k
  have h : ∀ i j : Fin 5, bilinearTensor (AlexanderQuandleAlgebras.basis (ZMod 5) φ F e5)
      (AlexanderQuandleAlgebras.basis (ZMod 5) φ F e5)
      (AlexanderQuandleAlgebras.basis (ZMod 5) φ F e5)
      (LinearMap.mul F _) i j k = if (k : ℕ) = ([[0, 4, 3, 2, 1], [2, 1, 0, 4, 3], [4, 3, 2, 1, 0], [1, 0, 4, 3, 2], [3, 2, 1, 0, 4]].getD i.val []).getD j.val 0 then 1 else 0 := by
    intro i j
    show structureTensor _ i j k = _
    rw [AlexanderQuandleAlgebras.structureTensor_basis]
    congr 1
    revert i j k
    decide
  simp only [alexanderQuandleSquaring, diagonalPolynomial, h]
  fin_cases k <;> simp [Fin.sum_univ_succ] <;> ring

end Catalogue.Tests.AlexanderQuandleAlgebras
