import Catalogue.ConjugationQuandleAlgebras
import Catalogue.Tests.Support.LeibnizNilpotent
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-! Checks of the definitions of the conjugation quandle algebras against the records O000282,
M000532, M000863, M000864, and M000865, with values computed outside Lean from the record's products
`e_a e_b = e_{b⁻¹ a b}` for the dihedral group of order six, realized as permutations of `ℤ/3`: the
quandle operation, the structure constants, a product, a commutator, and an associator over the
field with seven elements, and the squaring polynomials. -/

namespace Catalogue.Tests.ConjugationQuandleAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-- The field with seven elements. -/
instance : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-- The listing `r 0, r 1, r 2, sr 0, sr 1, sr 2` of the dihedral group of order six. -/
def e : DihedralGroup 3 ≃ Fin 6 := DihedralGroup.equivSum.trans finSumFinEquiv

/-- The operation `a ◁ b = b⁻¹ a b` of `Conj(D_3)` in the listing `e`. -/
example : ∀ i j : Fin 6, e (ConjugationQuandle.val
    (ConjugationQuandle.mk (e.symm i) * ConjugationQuandle.mk (e.symm j))) =
      ([[0, 0, 0, 0, 0, 0], [1, 1, 1, 2, 2, 2], [2, 2, 2, 1, 1, 1], [3, 5, 4, 3, 5, 4], [4, 3, 5, 5, 4, 3], [5, 4, 3, 4, 3, 5]].getD i.val []).getD j.val 0 := by
  decide

/-- The structure constants of `F[Conj(D_3)]` in the basis listed by `e`. -/
example (F : Type*) [Field F] : ∀ i j k : Fin 6,
    structureTensor (ConjugationQuandleAlgebras.basis (DihedralGroup 3) F e) i j k =
      if (k : ℕ) = ([[0, 0, 0, 0, 0, 0], [1, 1, 1, 2, 2, 2], [2, 2, 2, 1, 1, 1], [3, 5, 4, 3, 5, 4], [4, 3, 5, 5, 4, 3], [5, 4, 3, 4, 3, 5]].getD i.val []).getD j.val 0 then 1 else 0 := by
  intro i j k
  rw [ConjugationQuandleAlgebras.structureTensor_basis]
  congr 1
  revert i j k
  decide

/-- A product in `𝔽_7[Conj(D_3)]`. -/
example : ∀ k, (ConjugationQuandleAlgebras.basis (DihedralGroup 3) (ZMod 7) e).repr
    (conjugationQuandleMultiplication (DihedralGroup 3) (ZMod 7)
      ((ConjugationQuandleAlgebras.basis (DihedralGroup 3) (ZMod 7) e).equivFun.symm ![1, 2, 3, 4, 5, 6])
      ((ConjugationQuandleAlgebras.basis (DihedralGroup 3) (ZMod 7) e).equivFun.symm ![3, 1, 4, 1, 6, 2])) k = ![3, 1, 0, 0, 4, 6] k := by
  intro k
  rw [conjugationQuandleMultiplication, LinearMap.mul_apply', repr_mul]
  simp only [ConjugationQuandleAlgebras.structureTensor_basis, repr_equivFun_symm]
  revert k
  decide

/-- A commutator in `𝔽_7[Conj(D_3)]`. -/
example : ∀ k, (ConjugationQuandleAlgebras.basis (DihedralGroup 3) (ZMod 7) e).repr
    (conjugationQuandleCommutator (DihedralGroup 3) (ZMod 7)
      ((ConjugationQuandleAlgebras.basis (DihedralGroup 3) (ZMod 7) e).equivFun.symm ![1, 2, 3, 4, 5, 6])
      ((ConjugationQuandleAlgebras.basis (DihedralGroup 3) (ZMod 7) e).equivFun.symm ![3, 1, 4, 1, 6, 2])) k = ![3, 5, 3, 1, 3, 6] k := by
  intro k
  rw [conjugationQuandleCommutator, commutatorMap_apply, map_sub, Finsupp.sub_apply, repr_mul,
    repr_mul]
  simp only [ConjugationQuandleAlgebras.structureTensor_basis, repr_equivFun_symm]
  revert k
  decide

/-- An associator in `𝔽_7[Conj(D_3)]`. -/
example : ∀ k, (ConjugationQuandleAlgebras.basis (DihedralGroup 3) (ZMod 7) e).repr
    (conjugationQuandleAssociator (DihedralGroup 3) (ZMod 7)
      ((ConjugationQuandleAlgebras.basis (DihedralGroup 3) (ZMod 7) e).equivFun.symm ![1, 2, 3, 4, 5, 6])
      ((ConjugationQuandleAlgebras.basis (DihedralGroup 3) (ZMod 7) e).equivFun.symm ![3, 1, 4, 1, 6, 2])
      ((ConjugationQuandleAlgebras.basis (DihedralGroup 3) (ZMod 7) e).equivFun.symm ![2, 6, 1, 3, 0, 5])) k = ![0, 6, 1, 0, 5, 2] k := by
  intro k
  rw [conjugationQuandleAssociator, associatorMap_apply, map_sub, Finsupp.sub_apply, repr_mul,
    repr_mul]
  simp only [repr_mul, ConjugationQuandleAlgebras.structureTensor_basis, repr_equivFun_symm]
  revert k
  decide

/-- Squaring in `F[Conj(D_3)]` in the basis listed by `e`. -/
example (F : Type*) [Field F] : conjugationQuandleSquaring (DihedralGroup 3) F e =
    ![X 0 ^ 2 + X 0 * X 1 + X 0 * X 2 + X 0 * X 3 + X 0 * X 4 + X 0 * X 5, X 0 * X 1 + X 1 ^ 2 + X 1 * X 2 + X 2 * X 3 + X 2 * X 4 + X 2 * X 5, X 0 * X 2 + X 1 * X 2 + X 1 * X 3 + X 1 * X 4 + X 1 * X 5 + X 2 ^ 2, X 0 * X 3 + X 1 * X 4 + X 2 * X 5 + X 3 ^ 2 + 2 * X 4 * X 5, X 0 * X 4 + X 1 * X 5 + X 2 * X 3 + 2 * X 3 * X 5 + X 4 ^ 2, X 0 * X 5 + X 1 * X 3 + X 2 * X 4 + 2 * X 3 * X 4 + X 5 ^ 2] := by
  funext k
  have h : ∀ i j : Fin 6, bilinearTensor (ConjugationQuandleAlgebras.basis (DihedralGroup 3) F e)
      (ConjugationQuandleAlgebras.basis (DihedralGroup 3) F e)
      (ConjugationQuandleAlgebras.basis (DihedralGroup 3) F e)
      (LinearMap.mul F _) i j k = if (k : ℕ) = ([[0, 0, 0, 0, 0, 0], [1, 1, 1, 2, 2, 2], [2, 2, 2, 1, 1, 1], [3, 5, 4, 3, 5, 4], [4, 3, 5, 5, 4, 3], [5, 4, 3, 4, 3, 5]].getD i.val []).getD j.val 0 then 1 else 0 := by
    intro i j
    show structureTensor _ i j k = _
    rw [ConjugationQuandleAlgebras.structureTensor_basis]
    congr 1
    revert i j k
    decide
  simp only [conjugationQuandleSquaring, diagonalPolynomial, h]
  fin_cases k <;> simp [Fin.sum_univ_succ] <;> ring

end Catalogue.Tests.ConjugationQuandleAlgebras
