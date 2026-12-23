import Catalogue.TwoStepNilpotentAlgebrasOneDimensionalSquare
import Catalogue.Tests.Support.LeibnizNilpotent

/-! Checks of the definitions of `N(B)` against the records O000256, M000506, M000781, and M000782,
with values computed outside Lean from the record's products `u v = B(u, v) z` and `z a = a z = 0`:
all structure constants for two Gram matrices, the product and the commutator at sample points, and
the record's formulas `B(u, u) z` for squaring and `(B(u, v) - B(v, u)) z` for the commutator. -/

namespace Catalogue.Tests.TwoStepNilpotentAlgebrasOneDimensionalSquare

open Catalogue OpenTanuki MvPolynomial Module

/-- The structure constants of `N(B)` for the Gram matrix `!![1, 2; 3, 4]`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 3, TwoStepNilpotentAlgebrasOneDimensionalSquare.tensor 3 (!![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) ℤ) a b c =
    tableEntry [(0, 0, 2, 1), (0, 1, 2, 2), (1, 0, 2, 3), (1, 1, 2, 4)] a b c := by
  decide

/-- The structure constants of `N(B)` for the Gram matrix `!![2, -1, 0; 5, 0, 3; 1, 1, -2]`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 4, TwoStepNilpotentAlgebrasOneDimensionalSquare.tensor 4 (!![2, -1, 0; 5, 0, 3; 1, 1, -2] : Matrix (Fin 3) (Fin 3) ℤ) a b c =
    tableEntry [(0, 0, 3, 2), (0, 1, 3, -1), (1, 0, 3, 5), (1, 2, 3, 3), (2, 0, 3, 1), (2, 1, 3, 1),
      (2, 2, 3, -2)] a b c := by
  decide

/-- A product in `N(B)` over `ℚ`. -/
example : twoStepNilpotentMultiplication 4 ℚ !![1/2, 2, -1; 3, 0, 1; -2, 1, 4]
    (StructAlg.equivFun.symm ![1, -2, 3, 5])
    (StructAlg.equivFun.symm ![2, 5, -1, 3]) =
      StructAlg.equivFun.symm ![0, 0, 0, -7] := by
  refine StructAlg.ext fun k => ?_
  simp only [twoStepNilpotentMultiplication, LinearMap.mul_apply', StructAlg.mul_apply,
    StructAlg.equivFun_symm_apply', Fin.sum_univ_succ, Fin.sum_univ_zero]
  fin_cases k <;> norm_num [TwoStepNilpotentAlgebrasOneDimensionalSquare.tensor]

/-- A commutator in `N(B)` over `ℚ`, which is `(B(u, v) - B(v, u)) z`. -/
example : twoStepNilpotentCommutator 4 ℚ !![1/2, 2, -1; 3, 0, 1; -2, 1, 4]
    (StructAlg.equivFun.symm ![1, -2, 3, 5])
    (StructAlg.equivFun.symm ![2, 5, -1, 3]) =
      StructAlg.equivFun.symm ![0, 0, 0, -16] := by
  refine StructAlg.ext fun k => ?_
  simp only [twoStepNilpotentCommutator, commutatorMap_apply, StructAlg.sub_apply, StructAlg.mul_apply,
    StructAlg.equivFun_symm_apply', Fin.sum_univ_succ, Fin.sum_univ_zero]
  fin_cases k <;> norm_num [TwoStepNilpotentAlgebrasOneDimensionalSquare.tensor]

/-- Squaring in `N(B)` for `d = 3` is `B(u, u) z`. -/
example (F : Type*) [Field F] (B : Matrix (Fin 2) (Fin 2) F) : twoStepNilpotentSquaring 3 F B =
    ![0, 0, C (B 0 0) * X 0 ^ 2 + C (B 0 1 + B 1 0) * X 0 * X 1 + C (B 1 1) * X 1 ^ 2] := by
  funext k
  fin_cases k <;>
    simp [twoStepNilpotentSquaring, TwoStepNilpotentAlgebrasOneDimensionalSquare.basis, diagonalPolynomial, bilinearTensor,
      StructAlg.basis_mul_basis_apply, TwoStepNilpotentAlgebrasOneDimensionalSquare.tensor, Fin.sum_univ_succ]; ring

/-- The commutator in `N(B)` for `d = 3` is `(B(u, v) - B(v, u)) z`. -/
example (F : Type*) [Field F] (B : Matrix (Fin 2) (Fin 2) F) (x y : TwoStepNilpotentAlgebrasOneDimensionalSquare 3 F B) :
    twoStepNilpotentCommutator 3 F B x y =
      (∑ i : Fin 2, ∑ j : Fin 2, (B i j - B j i) * x i.castSucc * y j.castSucc) • TwoStepNilpotentAlgebrasOneDimensionalSquare.basis 3 F B 2 := by
  refine StructAlg.ext fun k => ?_
  simp only [twoStepNilpotentCommutator, commutatorMap_apply, StructAlg.sub_apply,
    StructAlg.mul_apply, StructAlg.smul_apply, TwoStepNilpotentAlgebrasOneDimensionalSquare.basis, StructAlg.basis_apply]
  fin_cases k <;> simp [Fin.sum_univ_succ, TwoStepNilpotentAlgebrasOneDimensionalSquare.tensor]; ring

end Catalogue.Tests.TwoStepNilpotentAlgebrasOneDimensionalSquare
