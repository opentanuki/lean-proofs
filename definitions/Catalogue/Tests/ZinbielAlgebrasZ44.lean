import Catalogue.ZinbielAlgebrasZ44
import Catalogue.Tests.Support.LeibnizNilpotent

/-! Checks of the definitions of `Z⁴₄(α)` against the records O000250, M000500, M000769, and
M000770, with values computed outside Lean from the record's products `e_1 e_1 := e_3`, `e_1 e_2 :=
e_4`, `e_2 e_1 := -α e_3`, and `e_2 e_2 := -e_4`: all structure constants for two values of `α`, the
bilinear maps at sample points, and the squaring polynomials. -/

namespace Catalogue.Tests.ZinbielAlgebrasZ44

open Catalogue OpenTanuki MvPolynomial Module

/-- The structure constants of `Z⁴₄(2)`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 4, ZinbielAlgebrasZ44.tensor (2 : ℤ) a b c =
    tableEntry [(0, 0, 2, 1), (0, 1, 3, 1), (1, 0, 2, -2), (1, 1, 3, -1)] a b c := by
  decide

/-- The structure constants of `Z⁴₄(-3)`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 4, ZinbielAlgebrasZ44.tensor (-3 : ℤ) a b c =
    tableEntry [(0, 0, 2, 1), (0, 1, 3, 1), (1, 0, 2, 3), (1, 1, 3, -1)] a b c := by
  decide

/-- A product in `Z⁴₄(1/2)` over `ℚ`. -/
example : zinbielZ44Multiplication ℚ (1/2)
    (StructAlg.equivFun.symm ![1, -2, 3, 5])
    (StructAlg.equivFun.symm ![2, 5, -1, 3]) =
      StructAlg.equivFun.symm ![0, 0, 4, 15] := by
  refine StructAlg.ext fun k => ?_
  simp only [zinbielZ44Multiplication, LinearMap.mul_apply', StructAlg.mul_apply,
    StructAlg.equivFun_symm_apply']
  fin_cases k <;> norm_num [Fin.sum_univ_succ, ZinbielAlgebrasZ44.tensor]

/-- A commutator in `Z⁴₄(1/2)` over `ℚ`. -/
example : zinbielZ44Commutator ℚ (1/2)
    (StructAlg.equivFun.symm ![1, -2, 3, 5])
    (StructAlg.equivFun.symm ![2, 5, -1, 3]) =
      StructAlg.equivFun.symm ![0, 0, 9/2, 9] := by
  refine StructAlg.ext fun k => ?_
  simp only [zinbielZ44Commutator, commutatorMap_apply, StructAlg.sub_apply, StructAlg.mul_apply,
    StructAlg.equivFun_symm_apply']
  fin_cases k <;> norm_num [Fin.sum_univ_succ, ZinbielAlgebrasZ44.tensor]

/-- Squaring in `Z⁴₄(α)` over a field. -/
example (F : Type*) [Field F] (α : F) : zinbielZ44Squaring F α =
    ![0, 0, X 0 ^ 2 + C (-α) * X 0 * X 1, X 0 * X 1 - X 1 ^ 2] := by
  funext k
  fin_cases k <;>
    simp [zinbielZ44Squaring, ZinbielAlgebrasZ44.basis, diagonalPolynomial, bilinearTensor,
      StructAlg.basis_mul_basis_apply, ZinbielAlgebrasZ44.tensor, Fin.sum_univ_succ] <;> ring

/-- The commutator is `(x_1 y_2 - x_2 y_1)(α e_3 + e_4)`, as the record states. -/
example (F : Type*) [Field F] (α : F) (x y : ZinbielAlgebrasZ44 F α) :
    zinbielZ44Commutator F α x y = (x 0 * y 1 - x 1 * y 0) •
      (α • ZinbielAlgebrasZ44.basis F α 2 + ZinbielAlgebrasZ44.basis F α 3) := by
  refine StructAlg.ext fun k => ?_
  simp only [zinbielZ44Commutator, commutatorMap_apply, StructAlg.sub_apply, StructAlg.mul_apply,
    StructAlg.smul_apply, StructAlg.add_apply, ZinbielAlgebrasZ44.basis, StructAlg.basis_apply]
  fin_cases k <;> simp [Fin.sum_univ_succ, ZinbielAlgebrasZ44.tensor] <;> ring

end Catalogue.Tests.ZinbielAlgebrasZ44
