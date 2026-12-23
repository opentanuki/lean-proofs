import Catalogue.CurrentHeisenbergLieAlgebras
import Catalogue.Tests.Support.LeibnizNilpotent

/-! Checks of the definitions of `𝔥_{2m+1} ⊗ F[t]/(t^2)` against the records O000205 and M000455,
with values computed outside Lean from the record's brackets `[x_i, y_i] = z`, `[x_i, y_i t] = z t`,
and `[x_i t, y_i] = z t` up to antisymmetry: all structure constants for 𝔥_3 ⊗ F[t]/(t^2), 𝔥_5 ⊗
F[t]/(t^2), and a bracket at a sample point. -/

namespace Catalogue.Tests.CurrentHeisenbergLieAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-- The structure constants of `𝔥_3 ⊗ F[t]/(t^2)`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 6, CurrentHeisenbergLieAlgebras.tensor 1 ℤ a b c =
    tableEntry [(0, 1, 2, 1), (0, 4, 5, 1), (1, 0, 2, -1), (1, 3, 5, -1), (3, 1, 5, 1), (4, 0, 5, -1)] a b c := by
  decide

/-- The structure constants of `𝔥_5 ⊗ F[t]/(t^2)`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 10, CurrentHeisenbergLieAlgebras.tensor 2 ℤ a b c =
    tableEntry [(0, 2, 4, 1), (0, 7, 9, 1), (1, 3, 4, 1), (1, 8, 9, 1), (2, 0, 4, -1), (2, 5, 9, -1),
      (3, 1, 4, -1), (3, 6, 9, -1), (5, 2, 9, 1), (6, 3, 9, 1), (7, 0, 9, -1),
      (8, 1, 9, -1)] a b c := by
  decide

/-- A bracket in `𝔥_3 ⊗ F[t]/(t^2)` over `ℚ`. -/
example : currentHeisenbergLieBracket 1 ℚ
    (StructAlg.equivFun.symm ![3, -2, 5, -1, 1, 1])
    (StructAlg.equivFun.symm ![1/2, -4, 2, -1, -4, 2]) =
      StructAlg.equivFun.symm ![0, 0, -11, 0, 0, -21/2] := by
  refine StructAlg.ext fun k => ?_
  simp only [currentHeisenbergLieBracket, LinearMap.mul_apply', StructAlg.mul_apply,
    StructAlg.equivFun_symm_apply']
  fin_cases k <;> norm_num [Fin.sum_univ_succ, CurrentHeisenbergLieAlgebras.tensor, HeisenbergLieAlgebras.tensor]

end Catalogue.Tests.CurrentHeisenbergLieAlgebras
