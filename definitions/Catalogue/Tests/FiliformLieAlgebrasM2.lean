import Catalogue.FiliformLieAlgebrasM2
import Catalogue.Tests.Support.LeibnizNilpotent

/-! Checks of the definitions of `𝔪_2(n)` against the records O000209 and M000459, with values
computed outside Lean from the record's brackets `[e_1, e_i] = e_{i+1}` for `2 ≤ i ≤ n - 1` and
`[e_2, e_j] = e_{j+2}` for `3 ≤ j ≤ n - 2`: all structure constants for 𝔪_2(5), 𝔪_2(7), and a
bracket at a sample point. -/

namespace Catalogue.Tests.FiliformLieAlgebrasM2

open Catalogue OpenTanuki MvPolynomial Module

/-- The structure constants of `𝔪_2(5)`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 5, FiliformLieAlgebrasM2.tensor 5 ℤ a b c =
    tableEntry [(0, 1, 2, 1), (0, 2, 3, 1), (0, 3, 4, 1), (1, 0, 2, -1), (1, 2, 4, 1), (2, 0, 3, -1),
      (2, 1, 4, -1), (3, 0, 4, -1)] a b c := by
  decide

/-- The structure constants of `𝔪_2(7)`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 7, FiliformLieAlgebrasM2.tensor 7 ℤ a b c =
    tableEntry [(0, 1, 2, 1), (0, 2, 3, 1), (0, 3, 4, 1), (0, 4, 5, 1), (0, 5, 6, 1), (1, 0, 2, -1),
      (1, 2, 4, 1), (1, 3, 5, 1), (1, 4, 6, 1), (2, 0, 3, -1), (2, 1, 4, -1), (3, 0, 4, -1),
      (3, 1, 5, -1), (4, 0, 5, -1), (4, 1, 6, -1), (5, 0, 6, -1)] a b c := by
  decide

/-- A bracket in `𝔪_2(7)` over `ℚ`. -/
example : filiformLieBracketM2 7 ℚ
    (StructAlg.equivFun.symm ![3, -2, 5, -1, 1, 1, 4])
    (StructAlg.equivFun.symm ![-4, 2, -1, -4, 2, -4, 5]) =
      StructAlg.equivFun.symm ![0, 0, -2, 17, -24, 20, -14] := by
  refine StructAlg.ext fun k => ?_
  simp only [filiformLieBracketM2, LinearMap.mul_apply', StructAlg.mul_apply,
    StructAlg.equivFun_symm_apply']
  fin_cases k <;> norm_num [Fin.sum_univ_succ, FiliformLieAlgebrasM2.tensor, FiliformLieAlgebrasM2.listed]

end Catalogue.Tests.FiliformLieAlgebrasM2
