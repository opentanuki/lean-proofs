import Catalogue.FiliformLieAlgebrasM1
import Catalogue.Tests.Support.LeibnizNilpotent

/-! Checks of the definitions of `𝔪_1(2k)` against the records O000210 and M000460, with values
computed outside Lean from the record's brackets `[e_1, e_i] = e_{i+1}` for `2 ≤ i ≤ 2k - 1` and
`[e_j, e_{2k+1-j}] = (-1)^{j+1} e_{2k}` for `2 ≤ j ≤ k`: all structure constants of `𝔪_1(6)` and `𝔪_1(8)`,
a bracket at a sample point, and the Jacobi identity on basis elements of `𝔪_1(6)`. -/

namespace Catalogue.Tests.FiliformLieAlgebrasM1

open Catalogue OpenTanuki MvPolynomial Module

/-- The structure constants of `𝔪_1(6)`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 6, FiliformLieAlgebrasM1.tensor 3 ℤ a b c =
    tableEntry [(0, 1, 2, 1), (0, 2, 3, 1), (0, 3, 4, 1), (0, 4, 5, 1), (1, 0, 2, -1), (1, 4, 5, -1),
      (2, 0, 3, -1), (2, 3, 5, 1), (3, 0, 4, -1), (3, 2, 5, -1), (4, 0, 5, -1),
      (4, 1, 5, 1)] a b c := by
  decide

/-- The structure constants of `𝔪_1(8)`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 8, FiliformLieAlgebrasM1.tensor 4 ℤ a b c =
    tableEntry [(0, 1, 2, 1), (0, 2, 3, 1), (0, 3, 4, 1), (0, 4, 5, 1), (0, 5, 6, 1), (0, 6, 7, 1),
      (1, 0, 2, -1), (1, 6, 7, -1), (2, 0, 3, -1), (2, 5, 7, 1), (3, 0, 4, -1),
      (3, 4, 7, -1), (4, 0, 5, -1), (4, 3, 7, 1), (5, 0, 6, -1), (5, 2, 7, -1),
      (6, 0, 7, -1), (6, 1, 7, 1)] a b c := by
  decide

/-- A bracket in `𝔪_1(6)` over `ℚ`. -/
example : filiformLieBracketM1 3 ℚ
    (StructAlg.equivFun.symm ![3, -2, 5, -1, 1, 1])
    (StructAlg.equivFun.symm ![1/2, -4, 2, -1, -4, 2]) =
      StructAlg.equivFun.symm ![0, 0, -11, 7/2, -5/2, -55/2] := by
  refine StructAlg.ext fun k => ?_
  simp only [filiformLieBracketM1, LinearMap.mul_apply', StructAlg.mul_apply,
    StructAlg.equivFun_symm_apply']
  fin_cases k <;> norm_num [Fin.sum_univ_succ, FiliformLieAlgebrasM1.tensor, FiliformLieAlgebrasM1.listed]

/-- The Jacobi identity on basis elements of `𝔪_1(6)`. -/
example : ∀ i j k l : Fin 6, ∑ m, FiliformLieAlgebrasM1.tensor 3 ℤ j k m * FiliformLieAlgebrasM1.tensor 3 ℤ i m l =
    ∑ m, FiliformLieAlgebrasM1.tensor 3 ℤ i j m * FiliformLieAlgebrasM1.tensor 3 ℤ m k l + ∑ m, FiliformLieAlgebrasM1.tensor 3 ℤ i k m * FiliformLieAlgebrasM1.tensor 3 ℤ j m l := by
  decide

end Catalogue.Tests.FiliformLieAlgebrasM1
