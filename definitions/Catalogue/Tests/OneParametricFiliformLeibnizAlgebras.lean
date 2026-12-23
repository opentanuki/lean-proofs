import Catalogue.OneParametricFiliformLeibnizAlgebras
import Catalogue.Tests.Support.LeibnizNilpotent

/-! Checks of the definitions of `F_n(θ)` against the records O000244, M000494, M000751, M000752,
and M000753, with values computed outside Lean from the record's products `e_i e_1 = e_{i+1}` for `2
≤ i ≤ n - 1` and `e_1 e_2 = θ e_n`: all structure constants for two sizes and two values of `θ`, the
bilinear and trilinear maps at sample points, and the squaring polynomials. -/

namespace Catalogue.Tests.OneParametricFiliformLeibnizAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-- The structure constants of `F_4(2)`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 4, OneParametricFiliformLeibnizAlgebras.tensor 4 (2 : ℤ) a b c =
    tableEntry [(0, 1, 3, 2), (1, 0, 2, 1), (2, 0, 3, 1)] a b c := by
  decide

/-- The structure constants of `F_4(-3)`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 4, OneParametricFiliformLeibnizAlgebras.tensor 4 (-3 : ℤ) a b c =
    tableEntry [(0, 1, 3, -3), (1, 0, 2, 1), (2, 0, 3, 1)] a b c := by
  decide

/-- The structure constants of `F_5(2)`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 5, OneParametricFiliformLeibnizAlgebras.tensor 5 (2 : ℤ) a b c =
    tableEntry [(0, 1, 4, 2), (1, 0, 2, 1), (2, 0, 3, 1), (3, 0, 4, 1)] a b c := by
  decide

/-- The structure constants of `F_5(-3)`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 5, OneParametricFiliformLeibnizAlgebras.tensor 5 (-3 : ℤ) a b c =
    tableEntry [(0, 1, 4, -3), (1, 0, 2, 1), (2, 0, 3, 1), (3, 0, 4, 1)] a b c := by
  decide

/-- A product in `F_5(1/2)` over `ℚ`. -/
example : filiformLeibnizMultiplication 5 ℚ (1/2)
    (StructAlg.equivFun.symm ![1, -2, 3, 5, 2])
    (StructAlg.equivFun.symm ![2, 5, -1, 3, -4]) =
      StructAlg.equivFun.symm ![0, 0, -4, 6, 25/2] := by
  refine StructAlg.ext fun k => ?_
  simp only [filiformLeibnizMultiplication, LinearMap.mul_apply', StructAlg.mul_apply,
    StructAlg.equivFun_symm_apply']
  fin_cases k <;> norm_num [Fin.sum_univ_succ, OneParametricFiliformLeibnizAlgebras.tensor]

/-- A commutator in `F_5(1/2)` over `ℚ`. -/
example : filiformLeibnizCommutator 5 ℚ (1/2)
    (StructAlg.equivFun.symm ![1, -2, 3, 5, 2])
    (StructAlg.equivFun.symm ![2, 5, -1, 3, -4]) =
      StructAlg.equivFun.symm ![0, 0, -9, 7, 23/2] := by
  refine StructAlg.ext fun k => ?_
  simp only [filiformLeibnizCommutator, commutatorMap_apply, StructAlg.sub_apply, StructAlg.mul_apply,
    StructAlg.equivFun_symm_apply']
  fin_cases k <;> norm_num [Fin.sum_univ_succ, OneParametricFiliformLeibnizAlgebras.tensor]

/-- An associator in `F_5(1/2)` over `ℚ`. -/
example : filiformLeibnizAssociator 5 ℚ (1/2)
    (StructAlg.equivFun.symm ![1, -2, 3, 5, 2])
    (StructAlg.equivFun.symm ![2, 5, -1, 3, -4])
    (StructAlg.equivFun.symm ![-1, 4, 2, -3, 1]) =
      StructAlg.equivFun.symm ![0, 0, 0, 4, -6] := by
  refine StructAlg.ext fun k => ?_
  simp only [filiformLeibnizAssociator, associatorMap_apply, StructAlg.sub_apply, StructAlg.mul_apply,
    StructAlg.equivFun_symm_apply']
  fin_cases k <;> norm_num [Fin.sum_univ_succ, OneParametricFiliformLeibnizAlgebras.tensor]

/-- Squaring in `F_5(θ)` over a field. -/
example (F : Type*) [Field F] (θ : F) : filiformLeibnizSquaring 5 F θ =
    ![0, 0, X 0 * X 1, X 0 * X 2, C (θ) * X 0 * X 1 + X 0 * X 3] := by
  funext k
  fin_cases k <;>
    simp [filiformLeibnizSquaring, OneParametricFiliformLeibnizAlgebras.basis, diagonalPolynomial, bilinearTensor,
      StructAlg.basis_mul_basis_apply, OneParametricFiliformLeibnizAlgebras.tensor, Fin.sum_univ_succ] <;> ring

end Catalogue.Tests.OneParametricFiliformLeibnizAlgebras
