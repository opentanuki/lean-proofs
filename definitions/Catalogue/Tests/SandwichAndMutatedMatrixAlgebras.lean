import Catalogue.SandwichMatrixAlgebras
import Catalogue.QuasiassociativeMatrixMutations
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

/-! Checks against the records O000108 (Sandwich matrix algebras), M000307, M000659, M000660,
O000234 (Mutations of full matrix algebras), M000484, M000742, M000743, and M000744: products,
commutators, squares, and an associator of sample matrices, with the expected values computed
outside Lean from the records' formulas `XPY` and `λ xy + (1 - λ) yx`; the computed commutator and
associator of the mutation agree with the record's identities `[x, y]_λ = (2λ - 1)(xy - yx)` and
`(x, y, z)_λ = λ(1 - λ)[[z, x], y]`. -/

namespace Catalogue.Tests.SandwichAndMutatedMatrixAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-- The sandwich matrix `P = ((1, 2), (0, 1), (3, -1))`. -/
abbrev P : Matrix (Fin 3) (Fin 2) ℤ := !![1, 2; 0, 1; 3, -1]

/-- The `2 × 3` matrix `X = ((1, 0, 2), (-1, 3, 1))`. -/
abbrev sx : SandwichMatrixAlgebras 2 3 ℤ P := ![1, 0, 2, -1, 3, 1]

/-- The `2 × 3` matrix `Y = ((2, 1, 0), (1, -1, 4))`. -/
abbrev sy : SandwichMatrixAlgebras 2 3 ℤ P := ![2, 1, 0, 1, -1, 4]

/-- `XPY = ((14, 7, 0), (4, 2, 0))`. -/
example : StructAlg.equivFun (sandwichMatrixMultiplication 2 3 ℤ P sx sy) =
    (![14, 7, 0, 4, 2, 0] : Fin 6 → ℤ) := by
  decide

/-- `XPY - YPX = ((17, -8, -9), (-12, 11, -23))`. -/
example : StructAlg.equivFun (sandwichMatrixCommutator 2 3 ℤ P sx sy) =
    (![17, -8, -9, -12, 11, -23] : Fin 6 → ℤ) := by
  decide

/-- `XPX = ((7, 0, 14), (2, 0, 4))`. -/
example : (fun o => eval ![1, 0, 2, -1, 3, 1] (sandwichMatrixSquaring 2 3 ℤ P o)) =
    ![7, 0, 14, 2, 0, 4] := by
  have hr : ⇑((SandwichMatrixAlgebras.basis 2 3 ℤ P).repr sx) = ![1, 0, 2, -1, 3, 1] := by
    funext k
    exact StructAlg.basis_repr sx k
  have hs : StructAlg.equivFun (sx * sx) = ![7, 0, 14, 2, 0, 4] := by decide
  funext o
  rw [← hr, sandwichMatrixSquaring, eval_diagonalPolynomial, LinearMap.mul_apply',
    SandwichMatrixAlgebras.basis, StructAlg.basis_repr, ← hs]
  rfl

/-! The mutation `M_2(F)^(λ)` over the field `F` with `101` elements, with `λ = 3`; the expected
values are those computed over the integers, all of absolute value below `101`, so that none of
the nonzero ones becomes zero modulo `101`. -/

instance : Fact (Nat.Prime 101) := ⟨by norm_num⟩

/-- The matrix `x = ((1, 2), (3, 4))`. -/
abbrev mx : QuasiassociativeMatrixMutations 2 (ZMod 101) 3 := ![1, 2, 3, 4]

/-- The matrix `y = ((0, 1), (2, -1))`. -/
abbrev my : QuasiassociativeMatrixMutations 2 (ZMod 101) 3 := ![0, 1, 2, -1]

/-- The matrix `z = ((1, -1), (0, 2))`. -/
abbrev mz : QuasiassociativeMatrixMutations 2 (ZMod 101) 3 := ![1, -1, 0, 2]

/-- `x ·_λ y = 3xy - 2yx = ((6, -11), (26, -3))`. -/
example : StructAlg.equivFun (mutatedMatrixProduct 2 (ZMod 101) 3 mx my) =
    (![6, -11, 26, -3] : Fin 4 → ZMod 101) := by
  decide

/-- The commutator is `(2λ - 1)(xy - yx) = ((5, -25), (45, -5))`. -/
example : StructAlg.equivFun (mutatedMatrixCommutator 2 (ZMod 101) 3 mx my) =
    (![5, -25, 45, -5] : Fin 4 → ZMod 101) := by
  decide

/-- The associator is `λ(1 - λ)[[z, x], y] = ((78, 6), (-90, -78))`. -/
example : StructAlg.equivFun (mutatedMatrixAssociator 2 (ZMod 101) 3 mx my mz) =
    (![78, 6, -90, -78] : Fin 4 → ZMod 101) := by
  decide

/-- The square under the mutated product is the matrix square `((7, 10), (15, 22))`. -/
example : (fun o => eval ![1, 2, 3, 4] (mutatedMatrixSquaring 2 (ZMod 101) 3 o)) =
    ![7, 10, 15, 22] := by
  have hr : ⇑((QuasiassociativeMatrixMutations.basis 2 (ZMod 101) 3).repr mx) = ![1, 2, 3, 4] := by
    funext k
    exact StructAlg.basis_repr mx k
  have hs : StructAlg.equivFun (mx * mx) = ![7, 10, 15, 22] := by decide
  funext o
  rw [← hr, mutatedMatrixSquaring, eval_diagonalPolynomial, LinearMap.mul_apply',
    QuasiassociativeMatrixMutations.basis, StructAlg.basis_repr, ← hs]
  rfl

end Catalogue.Tests.SandwichAndMutatedMatrixAlgebras
