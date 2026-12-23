import Catalogue.ZinbielAlgebraZ42
import Catalogue.Tests.Support.LeibnizNilpotent

/-! Checks of the definitions of `Z⁴₂` against the records O000248, M000498, M000763, M000764, and
M000765, with values computed outside Lean from the record's products `e_1 e_1 := e_3`, `e_1 e_3 :=
e_4`, `e_2 e_2 := e_4`, and `e_3 e_1 := 2 e_4`: all structure constants, the bilinear and trilinear
maps at sample points, and the squaring polynomials. -/

namespace Catalogue.Tests.ZinbielAlgebraZ42

open Catalogue OpenTanuki MvPolynomial Module

/-- The structure constants of `Z⁴₂`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 4, ZinbielAlgebraZ42.tensor ℤ a b c =
    tableEntry [(0, 0, 2, 1), (0, 2, 3, 1), (1, 1, 3, 1), (2, 0, 3, 2)] a b c := by
  decide

/-- A product in `Z⁴₂` over `ℚ`. -/
example : zinbielZ42Multiplication ℚ
    (StructAlg.equivFun.symm ![1, -2, 3, 5])
    (StructAlg.equivFun.symm ![2, 5, -1, 3]) =
      StructAlg.equivFun.symm ![0, 0, 2, 1] := by
  refine StructAlg.ext fun k => ?_
  simp only [zinbielZ42Multiplication, LinearMap.mul_apply', StructAlg.mul_apply,
    StructAlg.equivFun_symm_apply']
  fin_cases k <;> norm_num [Fin.sum_univ_succ, ZinbielAlgebraZ42.tensor]

/-- A commutator in `Z⁴₂` over `ℚ`. -/
example : zinbielZ42Commutator ℚ
    (StructAlg.equivFun.symm ![1, -2, 3, 5])
    (StructAlg.equivFun.symm ![2, 5, -1, 3]) =
      StructAlg.equivFun.symm ![0, 0, 0, 7] := by
  refine StructAlg.ext fun k => ?_
  simp only [zinbielZ42Commutator, commutatorMap_apply, StructAlg.sub_apply, StructAlg.mul_apply,
    StructAlg.equivFun_symm_apply']
  fin_cases k <;> norm_num [Fin.sum_univ_succ, ZinbielAlgebraZ42.tensor]

/-- An associator in `Z⁴₂` over `ℚ`, which equals `x(zy)`. -/
example : zinbielZ42Associator ℚ
    (StructAlg.equivFun.symm ![1, -2, 3, 5])
    (StructAlg.equivFun.symm ![2, 5, -1, 3])
    (StructAlg.equivFun.symm ![-1, 4, 2, -3]) =
      StructAlg.equivFun.symm ![0, 0, 0, -2] := by
  refine StructAlg.ext fun k => ?_
  simp only [zinbielZ42Associator, associatorMap_apply, StructAlg.sub_apply, StructAlg.mul_apply,
    StructAlg.equivFun_symm_apply']
  fin_cases k <;> norm_num [Fin.sum_univ_succ, ZinbielAlgebraZ42.tensor]

/-- Squaring in `Z⁴₂` over a field. -/
example (F : Type*) [Field F] : zinbielZ42Squaring F =
    ![0, 0, X 0 ^ 2, 3 * X 0 * X 2 + X 1 ^ 2] := by
  funext k
  fin_cases k <;>
    simp [zinbielZ42Squaring, ZinbielAlgebraZ42.basis, diagonalPolynomial, bilinearTensor,
      StructAlg.basis_mul_basis_apply, ZinbielAlgebraZ42.tensor, Fin.sum_univ_succ, map_ofNat] <;> ring

end Catalogue.Tests.ZinbielAlgebraZ42
