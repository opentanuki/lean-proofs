import Catalogue.NullFiliformLeibnizAlgebras
import Catalogue.Tests.Support.LeibnizNilpotent

/-! Checks of the definitions of `NF_n` against the records O000245, M000495, M000754, M000755, and
M000756, with values computed outside Lean from the record's products `e_i e_1 = e_{i+1}` for `1 ≤ i
≤ n - 1`: all structure constants for two sizes, the bilinear and trilinear maps at sample points,
and the squaring polynomials. -/

namespace Catalogue.Tests.NullFiliformLeibnizAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-- The structure constants of `NF_4`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 4, NullFiliformLeibnizAlgebras.tensor 4 ℤ a b c =
    tableEntry [(0, 0, 1, 1), (1, 0, 2, 1), (2, 0, 3, 1)] a b c := by
  decide

/-- The structure constants of `NF_5`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 5, NullFiliformLeibnizAlgebras.tensor 5 ℤ a b c =
    tableEntry [(0, 0, 1, 1), (1, 0, 2, 1), (2, 0, 3, 1), (3, 0, 4, 1)] a b c := by
  decide

/-- A product in `NF_5` over `ℚ`. -/
example : nullFiliformLeibnizMultiplication 5 ℚ
    (StructAlg.equivFun.symm ![1, -2, 3, 5, 2])
    (StructAlg.equivFun.symm ![2, 5, -1, 3, -4]) =
      StructAlg.equivFun.symm ![0, 2, -4, 6, 10] := by
  refine StructAlg.ext fun k => ?_
  simp only [nullFiliformLeibnizMultiplication, LinearMap.mul_apply', StructAlg.mul_apply,
    StructAlg.equivFun_symm_apply']
  fin_cases k <;> norm_num [Fin.sum_univ_succ, NullFiliformLeibnizAlgebras.tensor]

/-- A commutator in `NF_5` over `ℚ`. -/
example : nullFiliformLeibnizCommutator 5 ℚ
    (StructAlg.equivFun.symm ![1, -2, 3, 5, 2])
    (StructAlg.equivFun.symm ![2, 5, -1, 3, -4]) =
      StructAlg.equivFun.symm ![0, 0, -9, 7, 7] := by
  refine StructAlg.ext fun k => ?_
  simp only [nullFiliformLeibnizCommutator, commutatorMap_apply, StructAlg.sub_apply, StructAlg.mul_apply,
    StructAlg.equivFun_symm_apply']
  fin_cases k <;> norm_num [Fin.sum_univ_succ, NullFiliformLeibnizAlgebras.tensor]

/-- An associator in `NF_5` over `ℚ`. -/
example : nullFiliformLeibnizAssociator 5 ℚ
    (StructAlg.equivFun.symm ![1, -2, 3, 5, 2])
    (StructAlg.equivFun.symm ![2, 5, -1, 3, -4])
    (StructAlg.equivFun.symm ![-1, 4, 2, -3, 1]) =
      StructAlg.equivFun.symm ![0, 0, -2, 4, -6] := by
  refine StructAlg.ext fun k => ?_
  simp only [nullFiliformLeibnizAssociator, associatorMap_apply, StructAlg.sub_apply, StructAlg.mul_apply,
    StructAlg.equivFun_symm_apply']
  fin_cases k <;> norm_num [Fin.sum_univ_succ, NullFiliformLeibnizAlgebras.tensor]

/-- Squaring in `NF_5` over a field. -/
example (F : Type*) [Field F] : nullFiliformLeibnizSquaring 5 F =
    ![0, X 0 ^ 2, X 0 * X 1, X 0 * X 2, X 0 * X 3] := by
  funext k
  fin_cases k <;>
    simp [nullFiliformLeibnizSquaring, NullFiliformLeibnizAlgebras.basis, diagonalPolynomial, bilinearTensor,
      StructAlg.basis_mul_basis_apply, NullFiliformLeibnizAlgebras.tensor, Fin.sum_univ_succ] <;> ring

end Catalogue.Tests.NullFiliformLeibnizAlgebras
