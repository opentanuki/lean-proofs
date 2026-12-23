import Catalogue.TruncatedPositiveWittAlgebras
import Catalogue.Tests.Support.LeibnizNilpotent

/-! Checks of the definitions of `V_n` against the records O000211 and M000461, with values computed
outside Lean from the record's brackets `[e_i, e_j] = (j - i) e_{i+j}` for `i + j ≤ n`: all
structure constants for V_4, V_6, and a bracket at a sample point. -/

namespace Catalogue.Tests.TruncatedPositiveWittAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-- The structure constants of `V_4`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 4, TruncatedPositiveWittAlgebras.tensor 4 ℤ a b c =
    tableEntry [(0, 1, 2, 1), (0, 2, 3, 2), (1, 0, 2, -1), (2, 0, 3, -2)] a b c := by
  decide

/-- The structure constants of `V_6`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 6, TruncatedPositiveWittAlgebras.tensor 6 ℤ a b c =
    tableEntry [(0, 1, 2, 1), (0, 2, 3, 2), (0, 3, 4, 3), (0, 4, 5, 4), (1, 0, 2, -1), (1, 2, 4, 1),
      (1, 3, 5, 2), (2, 0, 3, -2), (2, 1, 4, -1), (3, 0, 4, -3), (3, 1, 5, -2),
      (4, 0, 5, -4)] a b c := by
  decide

/-- A bracket in `V_6` over `ℚ`. -/
example : truncatedPositiveWittBracket 6 ℚ
    (StructAlg.equivFun.symm ![3, -2, 5, -1, 1, 1])
    (StructAlg.equivFun.symm ![1/2, -4, 2, -1, -4, 2]) =
      StructAlg.equivFun.symm ![0, 0, -11, 7, 17/2, -54] := by
  refine StructAlg.ext fun k => ?_
  simp only [truncatedPositiveWittBracket, LinearMap.mul_apply', StructAlg.mul_apply,
    StructAlg.equivFun_symm_apply']
  fin_cases k <;> norm_num [Fin.sum_univ_succ, TruncatedPositiveWittAlgebras.tensor]

end Catalogue.Tests.TruncatedPositiveWittAlgebras
