import Catalogue.DifferentiationNovikovAlgebras
import Catalogue.Tests.Support.LeibnizNilpotent
import Mathlib.Algebra.Field.ZMod

/-! Checks of the definitions of the differentiation Novikov algebras against the records O000243,
M000493, M000748, M000749, and M000750, with values computed outside Lean from the record's products
`x^i ∘ x^j = j x^{i+j-1}`: all structure constants for `p = 3` and `p = 5`, and over the field with
five elements a product, a commutator, and an associator at sample points, which also agree with the
record's formulas `f g'`, `f g' - g f'`, and `-f g h''`; and the squaring polynomials for `p = 3`.
-/

namespace Catalogue.Tests.DifferentiationNovikovAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-- The structure constants for `p = 3`, entries `(a, b, c, v)`: `x^i ∘ x^j = j x^{i+j-1}`. -/
example : ∀ a b c : Fin 3, DifferentiationNovikovAlgebras.tensor 3 ℤ a b c =
    tableEntry [(0, 1, 0, 1), (0, 2, 1, 2), (1, 1, 1, 1), (1, 2, 2, 2), (2, 1, 2, 1)] a b c := by
  decide

/-- The structure constants for `p = 5`, entries `(a, b, c, v)`: `x^i ∘ x^j = j x^{i+j-1}`. -/
example : ∀ a b c : Fin 5, DifferentiationNovikovAlgebras.tensor 5 ℤ a b c =
    tableEntry [(0, 1, 0, 1), (0, 2, 1, 2), (0, 3, 2, 3), (0, 4, 3, 4), (1, 1, 1, 1), (1, 2, 2, 2),
      (1, 3, 3, 3), (1, 4, 4, 4), (2, 1, 2, 1), (2, 2, 3, 2), (2, 3, 4, 3), (3, 1, 3, 1),
      (3, 2, 4, 2), (4, 1, 4, 1)] a b c := by
  decide

/-- The field with five elements, of characteristic five. -/
instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- A product `f ∘ g = f g'` in `F_5[x]/(x^5)`. -/
example : StructAlg.equivFun (differentiationNovikovProduct 5 (ZMod 5)
    (StructAlg.equivFun.symm ![1, 2, 3, 4, 2])
    (StructAlg.equivFun.symm ![3, 1, 4, 1, 1])) =
      ![1, 0, 2, 3, 1] := by
  decide

/-- A commutator `f g' - g f'` in `F_5[x]/(x^5)`. -/
example : StructAlg.equivFun (differentiationNovikovCommutator 5 (ZMod 5)
    (StructAlg.equivFun.symm ![1, 2, 3, 4, 2])
    (StructAlg.equivFun.symm ![3, 1, 4, 1, 1])) =
      ![0, 0, 2, 1, 2] := by
  decide

/-- An associator `-f g h''` in `F_5[x]/(x^5)`. -/
example : StructAlg.equivFun (differentiationNovikovAssociator 5 (ZMod 5)
    (StructAlg.equivFun.symm ![1, 2, 3, 4, 2])
    (StructAlg.equivFun.symm ![3, 1, 4, 1, 1])
    (StructAlg.equivFun.symm ![2, 4, 1, 3, 3])) =
      ![4, 2, 1, 0, 3] := by
  decide

/-- Squaring `f ↦ f f'` in `F[x]/(x^3)` over a field of characteristic three, with the coefficient
`3` of `x_1 x_2` in the last coordinate reduced to zero. -/
example (F : Type*) [Field F] [CharP F 3] : differentiationNovikovSquaring 3 F =
    ![X 0 * X 1, 2 * X 0 * X 2 + X 1 ^ 2, 0] := by
  have h3 : (3 : MvPolynomial (Fin 3) F) = 0 := by
    rw [← map_ofNat (MvPolynomial.C (σ := Fin 3)) 3,
      show (3 : F) = 0 by exact_mod_cast CharP.cast_eq_zero F 3, map_zero]
  funext k
  fin_cases k
  · simp [differentiationNovikovSquaring, DifferentiationNovikovAlgebras.basis, diagonalPolynomial,
      bilinearTensor, StructAlg.basis_mul_basis_apply, DifferentiationNovikovAlgebras.tensor,
      Fin.sum_univ_succ]
  · simp [differentiationNovikovSquaring, DifferentiationNovikovAlgebras.basis, diagonalPolynomial,
      bilinearTensor, StructAlg.basis_mul_basis_apply, DifferentiationNovikovAlgebras.tensor,
      Fin.sum_univ_succ]
    ring
  · simp [differentiationNovikovSquaring, DifferentiationNovikovAlgebras.basis, diagonalPolynomial,
      bilinearTensor, StructAlg.basis_mul_basis_apply, DifferentiationNovikovAlgebras.tensor,
      Fin.sum_univ_succ]
    linear_combination (X 1 * X 2) * h3

end Catalogue.Tests.DifferentiationNovikovAlgebras
