import Catalogue.ZinbielAlgebrasZ45
import Catalogue.Tests.Support.LeibnizNilpotent

/-! Checks of the definitions of `Z⁴₅(α)` against the records O000251, M000501, M000771, and
M000772, with values computed outside Lean from the record's products `e_1 e_1 := e_4`, `e_1 e_2 :=
α e_4`, `e_2 e_1 := -α e_4`, `e_2 e_2 := e_4`, and `e_3 e_3 := e_4`: all structure constants for two
values of `α`, the bilinear maps at sample points, and the squaring polynomials. -/

namespace Catalogue.Tests.ZinbielAlgebrasZ45

open Catalogue OpenTanuki MvPolynomial Module

/-- The structure constants of `Z⁴₅(2)`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 4, ZinbielAlgebrasZ45.tensor (2 : ℤ) a b c =
    tableEntry [(0, 0, 3, 1), (0, 1, 3, 2), (1, 0, 3, -2), (1, 1, 3, 1), (2, 2, 3, 1)] a b c := by
  decide

/-- The structure constants of `Z⁴₅(-3)`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 4, ZinbielAlgebrasZ45.tensor (-3 : ℤ) a b c =
    tableEntry [(0, 0, 3, 1), (0, 1, 3, -3), (1, 0, 3, 3), (1, 1, 3, 1), (2, 2, 3, 1)] a b c := by
  decide

/-- A product in `Z⁴₅(1/2)` over `ℚ`. -/
example : zinbielZ45Multiplication ℚ (1/2)
    (StructAlg.equivFun.symm ![1, -2, 3, 5])
    (StructAlg.equivFun.symm ![2, 5, -1, 3]) =
      StructAlg.equivFun.symm ![0, 0, 0, -13/2] := by
  refine StructAlg.ext fun k => ?_
  simp only [zinbielZ45Multiplication, LinearMap.mul_apply', StructAlg.mul_apply,
    StructAlg.equivFun_symm_apply']
  fin_cases k <;> norm_num [Fin.sum_univ_succ, ZinbielAlgebrasZ45.tensor]

/-- A commutator in `Z⁴₅(1/2)` over `ℚ`. -/
example : zinbielZ45Commutator ℚ (1/2)
    (StructAlg.equivFun.symm ![1, -2, 3, 5])
    (StructAlg.equivFun.symm ![2, 5, -1, 3]) =
      StructAlg.equivFun.symm ![0, 0, 0, 9] := by
  refine StructAlg.ext fun k => ?_
  simp only [zinbielZ45Commutator, commutatorMap_apply, StructAlg.sub_apply, StructAlg.mul_apply,
    StructAlg.equivFun_symm_apply']
  fin_cases k <;> norm_num [Fin.sum_univ_succ, ZinbielAlgebrasZ45.tensor]

/-- Squaring in `Z⁴₅(α)` over a field. -/
example (F : Type*) [Field F] (α : F) : zinbielZ45Squaring F α =
    ![0, 0, 0, X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2] := by
  funext k
  fin_cases k <;>
    simp [zinbielZ45Squaring, ZinbielAlgebrasZ45.basis, diagonalPolynomial, bilinearTensor,
      StructAlg.basis_mul_basis_apply, ZinbielAlgebrasZ45.tensor, Fin.sum_univ_succ]; ring

/-- The commutator is `2α (x_1 y_2 - x_2 y_1) e_4`, as the record states. -/
example (F : Type*) [Field F] (α : F) (x y : ZinbielAlgebrasZ45 F α) :
    zinbielZ45Commutator F α x y = (2 * α * (x 0 * y 1 - x 1 * y 0)) • ZinbielAlgebrasZ45.basis F α 3 := by
  refine StructAlg.ext fun k => ?_
  simp only [zinbielZ45Commutator, commutatorMap_apply, StructAlg.sub_apply, StructAlg.mul_apply,
    StructAlg.smul_apply, ZinbielAlgebrasZ45.basis, StructAlg.basis_apply]
  fin_cases k <;> simp [Fin.sum_univ_succ, ZinbielAlgebrasZ45.tensor]; ring

end Catalogue.Tests.ZinbielAlgebrasZ45
