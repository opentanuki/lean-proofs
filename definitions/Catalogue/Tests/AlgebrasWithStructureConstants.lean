import Catalogue.AlgebrasWithStructureConstants

/-! Checks of the structure-constant definitions against the records O000128, M000328, M000696,
M000697, and M000698, for `d = 2` over `ℤ` with the nonzero constants `c 0 0 0 = 1`,
`c 0 1 1 = 2`, `c 1 0 0 = 3`, `c 1 1 0 = -1`, and `c 1 1 1 = 1`, a product that is neither
commutative nor associative. The values at `x = (2, -1)`, `y = (1, 3)`, and `z = (-2, 1)` were
computed outside Lean from the records' formulas `z_k = ∑ c_{ijk} x_i y_j`,
`∑ (c_{ijk} - c_{jik}) x_i y_j`, and `(xy)z - x(yz)`. -/

namespace Catalogue.Tests.AlgebrasWithStructureConstants

open Catalogue OpenTanuki MvPolynomial Module

/-- The structure constants of the test. -/
def c : Fin 2 → Fin 2 → Fin 2 → ℤ :=
  ![![![1, 0], ![0, 2]], ![![3, 0], ![-1, 1]]]

/-- The element with coordinates `v`. -/
def el (v : Fin 2 → ℤ) : AlgebrasWithStructureConstants 2 ℤ c := v

/-! The products of basis elements are the structure constants. -/

example (i j k : Fin 2) :
    (AlgebrasWithStructureConstants.basis 2 ℤ c i *
      AlgebrasWithStructureConstants.basis 2 ℤ c j) k = c i j k :=
  StructAlg.basis_mul_basis_apply i j k

example : structureConstantMultiplication 2 ℤ c (el ![2, -1]) (el ![1, 3]) = el ![2, 9] := by
  funext k
  fin_cases k <;> rfl

example : structureConstantMultiplication 2 ℤ c (el ![1, 3]) (el ![2, -1]) = el ![23, -5] := by
  funext k
  fin_cases k <;> rfl

example : structureConstantCommutator 2 ℤ c (el ![2, -1]) (el ![1, 3]) = el ![-21, 14] := by
  funext k
  fin_cases k <;> rfl

example : structureConstantAssociator 2 ℤ c (el ![2, -1]) (el ![1, 3]) (el ![-2, 1]) =
    el ![-95, -2] := by
  rw [structureConstantAssociator, associatorMap_apply]
  funext k
  fin_cases k <;> rfl

example : (fun k => eval ![2, -1] (structureConstantSquaring 2 ℤ c k)) = ![-3, -3] := by
  funext k
  have e := eval_diagonalPolynomial (AlgebrasWithStructureConstants.basis 2 ℤ c)
    (AlgebrasWithStructureConstants.basis 2 ℤ c)
    (LinearMap.mul ℤ (AlgebrasWithStructureConstants 2 ℤ c)) (el ![2, -1]) k
  simp only [AlgebrasWithStructureConstants.basis, StructAlg.basis_repr] at e
  rw [structureConstantSquaring]
  refine e.trans ?_
  fin_cases k <;> rfl

end Catalogue.Tests.AlgebrasWithStructureConstants
