import Catalogue.ZinbielAlgebraZ43
import Catalogue.Tests.Support.LeibnizNilpotent

/-! Checks of the definitions of `Z⁴₃` against the records O000249, M000499, M000766, M000767, and
M000768, with values computed outside Lean from the record's products `e_1 e_2 := e_3`, `e_1 e_3 :=
e_4`, `e_2 e_1 := -e_3`, and `e_2 e_2 := e_4`: all structure constants, the bilinear and trilinear
maps at sample points, and the squaring polynomials. -/

namespace Catalogue.Tests.ZinbielAlgebraZ43

open Catalogue OpenTanuki MvPolynomial Module

/-- The structure constants of `Z⁴₃`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 4, ZinbielAlgebraZ43.tensor ℤ a b c =
    tableEntry [(0, 1, 2, 1), (0, 2, 3, 1), (1, 0, 2, -1), (1, 1, 3, 1)] a b c := by
  decide

/-- A product in `Z⁴₃` over `ℚ`. -/
example : zinbielZ43Multiplication ℚ
    (StructAlg.equivFun.symm ![1, -2, 3, 5])
    (StructAlg.equivFun.symm ![2, 5, -1, 3]) =
      StructAlg.equivFun.symm ![0, 0, 9, -11] := by
  refine StructAlg.ext fun k => ?_
  simp only [zinbielZ43Multiplication, LinearMap.mul_apply', StructAlg.mul_apply,
    StructAlg.equivFun_symm_apply']
  fin_cases k <;> norm_num [Fin.sum_univ_succ, ZinbielAlgebraZ43.tensor]

/-- A commutator in `Z⁴₃` over `ℚ`. -/
example : zinbielZ43Commutator ℚ
    (StructAlg.equivFun.symm ![1, -2, 3, 5])
    (StructAlg.equivFun.symm ![2, 5, -1, 3]) =
      StructAlg.equivFun.symm ![0, 0, 18, -7] := by
  refine StructAlg.ext fun k => ?_
  simp only [zinbielZ43Commutator, commutatorMap_apply, StructAlg.sub_apply, StructAlg.mul_apply,
    StructAlg.equivFun_symm_apply']
  fin_cases k <;> norm_num [Fin.sum_univ_succ, ZinbielAlgebraZ43.tensor]

/-- An associator in `Z⁴₃` over `ℚ`, which equals `x(zy)`. -/
example : zinbielZ43Associator ℚ
    (StructAlg.equivFun.symm ![1, -2, 3, 5])
    (StructAlg.equivFun.symm ![2, 5, -1, 3])
    (StructAlg.equivFun.symm ![-1, 4, 2, -3]) =
      StructAlg.equivFun.symm ![0, 0, 0, -13] := by
  refine StructAlg.ext fun k => ?_
  simp only [zinbielZ43Associator, associatorMap_apply, StructAlg.sub_apply, StructAlg.mul_apply,
    StructAlg.equivFun_symm_apply']
  fin_cases k <;> norm_num [Fin.sum_univ_succ, ZinbielAlgebraZ43.tensor]

/-- Squaring in `Z⁴₃` over a field. -/
example (F : Type*) [Field F] : zinbielZ43Squaring F =
    ![0, 0, 0, X 0 * X 2 + X 1 ^ 2] := by
  funext k
  fin_cases k <;>
    simp [zinbielZ43Squaring, ZinbielAlgebraZ43.basis, diagonalPolynomial, bilinearTensor,
      StructAlg.basis_mul_basis_apply, ZinbielAlgebraZ43.tensor, Fin.sum_univ_succ] <;> ring

end Catalogue.Tests.ZinbielAlgebraZ43
