import Catalogue.HeisenbergLieAlgebras
import Catalogue.Tests.Support.LeibnizNilpotent

/-! Checks of the Heisenberg definitions against the records O000204 and M000454, with values
computed outside Lean from the record's brackets `[x_i, y_i] = z` and `[y_i, x_i] = -z`: all
structure constants for `m = 2` and `m = 3`, and brackets at sample points. -/

namespace Catalogue.Tests.HeisenbergLieAlgebras

open Catalogue OpenTanuki Module

/-- The structure constants of `𝔥_5` in the basis `x_1, x_2, y_1, y_2, z`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 5, HeisenbergLieAlgebras.tensor 2 ℤ a b c =
    tableEntry [(0, 2, 4, 1), (1, 3, 4, 1), (2, 0, 4, -1), (3, 1, 4, -1)] a b c := by
  decide

/-- The structure constants of `𝔥_7` in the basis `x_1, x_2, x_3, y_1, y_2, y_3, z`. -/
example : ∀ a b c : Fin 7, HeisenbergLieAlgebras.tensor 3 ℤ a b c =
    tableEntry [(0, 3, 6, 1), (1, 4, 6, 1), (2, 5, 6, 1), (3, 0, 6, -1), (4, 1, 6, -1),
      (5, 2, 6, -1)] a b c := by
  decide

/-- The bracket of two elements of `𝔥_5(ℚ)`. -/
example : heisenbergLieBracket 2 ℚ (StructAlg.equivFun.symm ![1, 2, 3, 4, 5])
    (StructAlg.equivFun.symm ![1/2, -1, 0, 2, 7]) = StructAlg.equivFun.symm ![0, 0, 0, 0, 13/2] := by
  refine StructAlg.ext fun k => ?_
  rw [heisenbergLieBracket, LinearMap.mul_apply', mul_equivFun_symm_apply,
    StructAlg.equivFun_symm_apply']
  fin_cases k <;> norm_num [Fin.sum_univ_succ, HeisenbergLieAlgebras.tensor]

/-- The bracket of two elements of `𝔥_7(ℚ)`. -/
example : heisenbergLieBracket 3 ℚ (StructAlg.equivFun.symm ![1, -2, 3, 0, 4, 1, 5])
    (StructAlg.equivFun.symm ![2, 1, -1, 3, 0, 1/3, 2]) =
      StructAlg.equivFun.symm ![0, 0, 0, 0, 0, 0, 1] := by
  refine StructAlg.ext fun k => ?_
  rw [heisenbergLieBracket, LinearMap.mul_apply', mul_equivFun_symm_apply,
    StructAlg.equivFun_symm_apply']
  fin_cases k <;> norm_num [Fin.sum_univ_succ, HeisenbergLieAlgebras.tensor]

/-- The bracket map is the Lie bracket: `[x_1, y_1] = z` in `𝔥_5(ℚ)`. -/
example : ⁅HeisenbergLieAlgebras.basis 2 ℚ 0, HeisenbergLieAlgebras.basis 2 ℚ 2⁆ =
    HeisenbergLieAlgebras.basis 2 ℚ 4 := by
  refine StructAlg.ext fun k => ?_
  rw [← heisenbergLieBracket_apply, heisenbergLieBracket, LinearMap.mul_apply',
    HeisenbergLieAlgebras.basis, StructAlg.basis_mul_basis_apply, StructAlg.basis_apply]
  fin_cases k <;> simp [HeisenbergLieAlgebras.tensor]

end Catalogue.Tests.HeisenbergLieAlgebras
