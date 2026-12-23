import Catalogue.LeibnizAlgebrasL34
import Catalogue.Tests.Support.LeibnizNilpotent

/-! Checks of the definitions of `L³₄(α)` against the records O000247, M000497, M000760, M000761,
and M000762, with values computed outside Lean from the record's products `e_1 e_3 = α e_1`, `e_2
e_3 = e_2`, `e_3 e_2 = -e_2`, and `e_3 e_3 = e_1`: all structure constants for two values of `α`,
the three bilinear and trilinear maps at sample points, and the squaring polynomials. -/

namespace Catalogue.Tests.LeibnizAlgebrasL34

open Catalogue OpenTanuki MvPolynomial Module

/-- The structure constants of `L³₄(2)`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 3, LeibnizAlgebrasL34.tensor (2 : ℤ) a b c =
    tableEntry [(0, 2, 0, 2), (1, 2, 1, 1), (2, 1, 1, -1), (2, 2, 0, 1)] a b c := by
  decide

/-- The structure constants of `L³₄(-3)`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 3, LeibnizAlgebrasL34.tensor (-3 : ℤ) a b c =
    tableEntry [(0, 2, 0, -3), (1, 2, 1, 1), (2, 1, 1, -1), (2, 2, 0, 1)] a b c := by
  decide

/-- A product in `L³₄(1/2)` over `ℚ`. -/
example : leibnizL34Multiplication ℚ (1/2)
    (StructAlg.equivFun.symm ![1, -2, 3])
    (StructAlg.equivFun.symm ![2, 5, -1]) =
      StructAlg.equivFun.symm ![-7/2, -13, 0] := by
  refine StructAlg.ext fun k => ?_
  simp only [leibnizL34Multiplication, LinearMap.mul_apply', StructAlg.mul_apply,
    StructAlg.equivFun_symm_apply']
  fin_cases k <;> norm_num [Fin.sum_univ_succ, LeibnizAlgebrasL34.tensor]

/-- A commutator in `L³₄(1/2)` over `ℚ`. -/
example : leibnizL34Commutator ℚ (1/2)
    (StructAlg.equivFun.symm ![1, -2, 3])
    (StructAlg.equivFun.symm ![2, 5, -1]) =
      StructAlg.equivFun.symm ![-7/2, -26, 0] := by
  refine StructAlg.ext fun k => ?_
  simp only [leibnizL34Commutator, commutatorMap_apply, StructAlg.sub_apply, StructAlg.mul_apply,
    StructAlg.equivFun_symm_apply']
  fin_cases k <;> norm_num [Fin.sum_univ_succ, LeibnizAlgebrasL34.tensor]

/-- An associator in `L³₄(1/2)` over `ℚ`, which equals `(xz)y`. -/
example : leibnizL34Associator ℚ (1/2)
    (StructAlg.equivFun.symm ![1, -2, 3])
    (StructAlg.equivFun.symm ![2, 5, -1])
    (StructAlg.equivFun.symm ![-1, 4, 2]) =
      StructAlg.equivFun.symm ![-7/2, 16, 0] := by
  refine StructAlg.ext fun k => ?_
  simp only [leibnizL34Associator, associatorMap_apply, StructAlg.sub_apply, StructAlg.mul_apply,
    StructAlg.equivFun_symm_apply']
  fin_cases k <;> norm_num [Fin.sum_univ_succ, LeibnizAlgebrasL34.tensor]

/-- Squaring in `L³₄(α)` over a field. -/
example (F : Type*) [Field F] (α : F) : leibnizL34Squaring F α =
    ![C (α) * X 0 * X 2 + X 2 ^ 2, 0, 0] := by
  funext k
  fin_cases k <;>
    simp [leibnizL34Squaring, LeibnizAlgebrasL34.basis, diagonalPolynomial, bilinearTensor,
      StructAlg.basis_mul_basis_apply, LeibnizAlgebrasL34.tensor, Fin.sum_univ_succ] <;> ring

end Catalogue.Tests.LeibnizAlgebrasL34
