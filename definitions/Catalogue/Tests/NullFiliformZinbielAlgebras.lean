import Catalogue.NullFiliformZinbielAlgebras
import Catalogue.Tests.Support.LeibnizNilpotent

/-! Checks of the definitions of `Z^d_1` against the records O000246, M000496, M000757, M000758, and
M000759, with values computed outside Lean from the record's products `e_i e_j = binom(i + j - 1, j)
e_{i+j}` for `i + j ≤ d`: all structure constants for two sizes, the bilinear and trilinear maps at
sample points, and the squaring polynomials. -/

namespace Catalogue.Tests.NullFiliformZinbielAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-- The structure constants of `Z^4_1`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 4, NullFiliformZinbielAlgebras.tensor 4 ℤ a b c =
    tableEntry [(0, 0, 1, 1), (0, 1, 2, 1), (0, 2, 3, 1), (1, 0, 2, 2), (1, 1, 3, 3), (2, 0, 3, 3)] a b c := by
  decide

/-- The structure constants of `Z^5_1`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 5, NullFiliformZinbielAlgebras.tensor 5 ℤ a b c =
    tableEntry [(0, 0, 1, 1), (0, 1, 2, 1), (0, 2, 3, 1), (0, 3, 4, 1), (1, 0, 2, 2), (1, 1, 3, 3),
      (1, 2, 4, 4), (2, 0, 3, 3), (2, 1, 4, 6), (3, 0, 4, 4)] a b c := by
  decide

/-- A product in `Z^5_1` over `ℚ`. -/
example : nullFiliformZinbielMultiplication 5 ℚ
    (StructAlg.equivFun.symm ![1, -2, 3, 5, 2])
    (StructAlg.equivFun.symm ![2, 5, -1, 3, -4]) =
      StructAlg.equivFun.symm ![0, 2, -3, -13, 141] := by
  refine StructAlg.ext fun k => ?_
  simp only [nullFiliformZinbielMultiplication, LinearMap.mul_apply', StructAlg.mul_apply,
    StructAlg.equivFun_symm_apply']
  fin_cases k <;> norm_num [Fin.sum_univ_succ, NullFiliformZinbielAlgebras.tensor, Nat.choose_two_right]

/-- A commutator in `Z^5_1` over `ℚ`. -/
example : nullFiliformZinbielCommutator 5 ℚ
    (StructAlg.equivFun.symm ![1, -2, 3, 5, 2])
    (StructAlg.equivFun.symm ![2, 5, -1, 3, -4]) =
      StructAlg.equivFun.symm ![0, 0, -9, 14, 47] := by
  refine StructAlg.ext fun k => ?_
  simp only [nullFiliformZinbielCommutator, commutatorMap_apply, StructAlg.sub_apply, StructAlg.mul_apply,
    StructAlg.equivFun_symm_apply']
  fin_cases k <;> norm_num [Fin.sum_univ_succ, NullFiliformZinbielAlgebras.tensor, Nat.choose_two_right]

/-- An associator in `Z^5_1` over `ℚ`. -/
example : nullFiliformZinbielAssociator 5 ℚ
    (StructAlg.equivFun.symm ![1, -2, 3, 5, 2])
    (StructAlg.equivFun.symm ![2, 5, -1, 3, -4])
    (StructAlg.equivFun.symm ![-1, 4, 2, -3, 1]) =
      StructAlg.equivFun.symm ![0, 0, -2, 23, -51] := by
  refine StructAlg.ext fun k => ?_
  simp only [nullFiliformZinbielAssociator, associatorMap_apply, StructAlg.sub_apply, StructAlg.mul_apply,
    StructAlg.equivFun_symm_apply']
  fin_cases k <;> norm_num [Fin.sum_univ_succ, NullFiliformZinbielAlgebras.tensor, Nat.choose_two_right]

/-- Squaring in `Z^5_1` over a field. -/
example (F : Type*) [Field F] : nullFiliformZinbielSquaring 5 F =
    ![0, X 0 ^ 2, 3 * X 0 * X 1, 4 * X 0 * X 2 + 3 * X 1 ^ 2, 5 * X 0 * X 3 + 10 * X 1 * X 2] := by
  funext k
  fin_cases k <;>
    simp [nullFiliformZinbielSquaring, NullFiliformZinbielAlgebras.basis, diagonalPolynomial, bilinearTensor,
      StructAlg.basis_mul_basis_apply, NullFiliformZinbielAlgebras.tensor, Fin.sum_univ_succ,
      Nat.choose_two_right, map_ofNat] <;> ring

end Catalogue.Tests.NullFiliformZinbielAlgebras
