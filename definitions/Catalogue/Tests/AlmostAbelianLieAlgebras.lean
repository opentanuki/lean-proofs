import Catalogue.AlmostAbelianLieAlgebras
import Catalogue.Tests.Support.LeibnizNilpotent

/-! Checks of the definitions of the almost-abelian Lie algebras against the records O000206 and
M000456, with values computed outside Lean from the record's brackets `[e_0, e_j] = ∑_i D_{ij} e_i =
-[e_j, e_0]`: all structure constants for two matrices `D`, and a bracket at a sample point. -/

namespace Catalogue.Tests.AlmostAbelianLieAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-- The structure constants of `F ⋉_D F^2` for `D = !![1, 2; 3, 4]`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 3, AlmostAbelianLieAlgebras.tensor 3 (!![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) ℤ) a b c =
    tableEntry [(0, 1, 1, 1), (0, 1, 2, 3), (0, 2, 1, 2), (0, 2, 2, 4), (1, 0, 1, -1), (1, 0, 2, -3),
      (2, 0, 1, -2), (2, 0, 2, -4)] a b c := by
  decide

/-- The structure constants of `F ⋉_D F^3` for `D = !![0, 1, 0; 0, 0, 1; 2, -1, 5]`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 4, AlmostAbelianLieAlgebras.tensor 4 (!![0, 1, 0; 0, 0, 1; 2, -1, 5] : Matrix (Fin 3) (Fin 3) ℤ) a b c =
    tableEntry [(0, 1, 3, 2), (0, 2, 1, 1), (0, 2, 3, -1), (0, 3, 2, 1), (0, 3, 3, 5), (1, 0, 3, -2),
      (2, 0, 1, -1), (2, 0, 3, 1), (3, 0, 2, -1), (3, 0, 3, -5)] a b c := by
  decide

/-- A bracket in `F ⋉_D F^3` over `ℚ` for `D = !![1/2, 2, -1; 3, 0, 1; -2, 1, 4]`. -/
example : almostAbelianLieBracket 4 ℚ !![1/2, 2, -1; 3, 0, 1; -2, 1, 4]
    (StructAlg.equivFun.symm ![1, -2, 3, 5])
    (StructAlg.equivFun.symm ![2, 5, -1, 3]) =
      StructAlg.equivFun.symm ![0, -5/2, 20, -53] := by
  refine StructAlg.ext fun k => ?_
  simp only [almostAbelianLieBracket, LinearMap.mul_apply', StructAlg.mul_apply,
    StructAlg.equivFun_symm_apply', Fin.sum_univ_succ, Fin.sum_univ_zero]
  fin_cases k <;> norm_num [AlmostAbelianLieAlgebras.tensor]

end Catalogue.Tests.AlmostAbelianLieAlgebras
