import Catalogue.Maps.CliffordOuterProduct
import Catalogue.Maps.CliffordLeftContraction
import Catalogue.Maps.CliffordRightContraction
import Catalogue.Maps.CliffordScalarProduct
import Catalogue.Maps.CliffordInnerProduct
import Catalogue.Maps.CliffordCommutator
import Catalogue.Maps.CliffordGradeInvolution
import Catalogue.Maps.CliffordConjugation
import Catalogue.Maps.CliffordSquaredNorm
import Catalogue.Maps.CliffordInverse
import Catalogue.Maps.CliffordVersorSandwichProduct
import Catalogue.Maps.CliffordRotorSandwichProduct

/-! Checks of the maps of the Clifford algebras against the records M001209 (outer product),
M001210 (left contraction), M001211 (right contraction), M001212 (scalar product), M001213 (inner
product), M000692 (commutator), M000694 (grade involution), M000695 (Clifford conjugation),
M001214 (versor sandwich product), M001215 (rotor sandwich product), M001604 (squared norm), and
M001605 (inverse). The bilinear maps, the involutions, the sandwich products, and the squared norm
are checked on `Cl_{2,1}`, whose generators `e_1` and `e_2` square to `1` and `e_3` to `-1`, against
values computed outside Lean from the records' formulas on subsets. The inverse is checked on the
complex numbers `Cl_{0,1}(F)` and on `Cl_{1,1}(F)`, whose blades anticommute. -/

namespace Catalogue.Tests.CliffordAlgebraMaps

open Catalogue OpenTanuki MvPolynomial Module

/-- A sample element `x` of `Cl_{2,1}(ℤ)`. -/
abbrev x : Fin 8 → ℤ := ![1, 2, -1, 3, 2, -2, 1, 1]

/-- A sample element `y` of `Cl_{2,1}(ℤ)`. -/
abbrev y : Fin 8 → ℤ := ![2, -1, 1, 0, 3, 1, 1, -1]

/-! The bilinear maps on `x` and `y`. -/

example : StructAlg.equivFun (cliffordOuterProduct 2 1 ℤ (StructAlg.equivFun.symm x)
    (StructAlg.equivFun.symm y)) = ![2, 3, -1, 7, 7, 5, -2, 14] := by
  decide

example : StructAlg.equivFun (cliffordLeftContraction 2 1 ℤ (StructAlg.equivFun.symm x)
    (StructAlg.equivFun.symm y)) = ![-9, 0, 1, 2, 7, 0, -1, -1] := by
  decide

example : StructAlg.equivFun (cliffordRightContraction 2 1 ℤ (StructAlg.equivFun.symm x)
    (StructAlg.equivFun.symm y)) = ![-9, 14, -3, 3, 1, -5, 1, 2] := by
  decide

example : StructAlg.equivFun (cliffordInnerProduct 2 1 ℤ (StructAlg.equivFun.symm x)
    (StructAlg.equivFun.symm y)) = ![-9, 14, -2, 5, 8, -5, 0, 1] := by
  decide

example : StructAlg.equivFun (cliffordCommutator 2 1 ℤ (StructAlg.equivFun.symm x)
    (StructAlg.equivFun.symm y)) = ![0, 22, 4, -4, -4, 22, -16, 0] := by
  decide

example : cliffordScalarProduct 2 1 ℤ (StructAlg.equivFun.symm x) (StructAlg.equivFun.symm y) =
    ![-9] := by
  decide

/-! The grade involution multiplies the blades by `![1, -1, -1, 1, -1, 1, 1, -1]`, and the Clifford conjugation by
`![1, -1, -1, -1, -1, -1, -1, 1]`. -/

example (z : CliffordAlgebras 2 1 ℤ) (a : Fin 8) :
    cliffordGradeInvolution 2 1 ℤ z a = (![1, -1, -1, 1, -1, 1, 1, -1] : Fin 8 → ℤ) a * z a := by
  rw [cliffordGradeInvolution_apply]
  congr 1
  revert a
  decide

example (z : CliffordAlgebras 2 1 ℤ) (a : Fin 8) :
    cliffordConjugation 2 1 ℤ z a = (![1, -1, -1, -1, -1, -1, -1, 1] : Fin 8 → ℤ) a * z a := by
  rw [cliffordConjugation_apply]
  congr 1
  revert a
  decide

/-! The squared norm of `x`. -/

example : eval x (cliffordSquaredNorm 2 1 ℤ 0) = 5 := by
  simp only [cliffordSquaredNorm, map_sum, map_mul, eval_C, map_pow, eval_X]
  decide

/-! The versor sandwich product of `V = 1 + 2 e_1 - e_2 + 3 e_{12} + e_{13} - 2 e_{23} + e_{123}` and
`v = 2 e_1 - e_2 + 3 e_3`, and the rotor sandwich product of `V = 2 + e_{12} - e_{13} + 3 e_{23}` and
`v`. -/

example : ∀ i, eval (![1, 2, -1, 3, 0, 1, -2, 1, 2, -1, 3] : Fin 11 → ℤ) (cliffordVersorSandwichProduct 2 1 ℤ i) =
    (![20, 23, 1] : Fin 3 → ℤ) i := by
  intro i
  refine (eval_cliffordVersorSandwichProduct _ i).trans ?_
  revert i
  decide +kernel

example : ∀ i, eval (![2, 1, -1, 3, 2, -1, 3] : Fin 7 → ℤ) (cliffordRotorSandwichProduct 2 1 ℤ i) =
    (![-14, -73, 75] : Fin 3 → ℤ) i := by
  intro i
  refine (eval_cliffordRotorSandwichProduct _ i).trans ?_
  revert i
  decide +kernel

/-! The inverse in `Cl_{0,1}(F)`: `(a + b e_1)⁻¹ = (a - b e_1) / (a^2 + b^2)`. -/

open StraightLine.Division (vars RatFun) in
example (F : Type*) [Field F] :
    cliffordInverse 0 1 F = ![vars 2 F 0 / (vars 2 F 0 ^ 2 + vars 2 F 1 ^ 2),
      -vars 2 F 1 / (vars 2 F 0 ^ 2 + vars 2 F 1 ^ 2)] := by
  have hZ : ∀ a b c, CliffordAlgebras.tensor 0 1 ℤ a b c =
      (![![![1, 0], ![0, 1]], ![![0, 1], ![-1, 0]]] : Fin 2 → Fin 2 → Fin 2 → ℤ) a b c := by
    decide
  have hT : ∀ a b c, CliffordAlgebras.tensor 0 1 F a b c =
      ((![![![1, 0], ![0, 1]], ![![0, 1], ![-1, 0]]] : Fin 2 → Fin 2 → Fin 2 → ℤ) a b c : F) := by
    intro a b c
    rw [← CliffordAlgebras.map_tensor (Int.castRingHom F), hZ, eq_intCast]
  have h1 : ∀ a, (CliffordAlgebras.basis 0 1 F).repr 1 a = ![1, 0] a := by
    intro a
    rw [CliffordAlgebras.basis_repr]
    fin_cases a <;> simp [StructAlg.basis_apply, show (1 : CliffordAlgebras 0 1 F) =
      StructAlg.basis ⟨0, Nat.two_pow_pos _⟩ from rfl]
  have hN : vars 2 F 0 ^ 2 + vars 2 F 1 ^ 2 ≠ 0 := by
    intro h
    have h' : (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) F) = 0 := by
      apply IsFractionRing.injective (MvPolynomial (Fin 2) F) (RatFun 2 F)
      simpa [StraightLine.Division.vars] using h
    have := congrArg (eval ![1, 0]) h'
    simp at this
  funext o
  simp only [cliffordInverse, inverseRational, CliffordAlgebras.structureTensor_basis', hT, h1]
  rw [Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two]
  fin_cases o <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> field_simp

/-! The inverse in `Cl_{1,1}(F)`, whose blades `e_1` and `e_2` anticommute: `(a + b e_1 + c e_2 + d e_{12})⁻¹ = (a - b e_1 - c e_2 - d e_{12}) / (a^2 - b^2 + c^2 - d^2)`, computed outside Lean by solving `L_x y = u`. -/

open StraightLine.Division (vars RatFun) in
example (F : Type*) [Field F] :
    cliffordInverse 1 1 F = ![vars 4 F 0 / (vars 4 F 0 ^ 2 - vars 4 F 1 ^ 2 + vars 4 F 2 ^ 2 - vars 4 F 3 ^ 2), -vars 4 F 1 / (vars 4 F 0 ^ 2 - vars 4 F 1 ^ 2 + vars 4 F 2 ^ 2 - vars 4 F 3 ^ 2),
      -vars 4 F 2 / (vars 4 F 0 ^ 2 - vars 4 F 1 ^ 2 + vars 4 F 2 ^ 2 - vars 4 F 3 ^ 2), -vars 4 F 3 / (vars 4 F 0 ^ 2 - vars 4 F 1 ^ 2 + vars 4 F 2 ^ 2 - vars 4 F 3 ^ 2)] := by
  have hZ : ∀ a b c, CliffordAlgebras.tensor 1 1 ℤ a b c =
      (![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]], ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0]], ![![0, 0, 1, 0], ![0, 0, 0, -1], ![-1, 0, 0, 0], ![0, 1, 0, 0]], ![![0, 0, 0, 1], ![0, 0, -1, 0], ![0, -1, 0, 0], ![1, 0, 0, 0]]] : Fin 4 → Fin 4 → Fin 4 → ℤ) a b c := by
    decide
  have hT : ∀ a b c, CliffordAlgebras.tensor 1 1 F a b c =
      ((![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]], ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0]], ![![0, 0, 1, 0], ![0, 0, 0, -1], ![-1, 0, 0, 0], ![0, 1, 0, 0]], ![![0, 0, 0, 1], ![0, 0, -1, 0], ![0, -1, 0, 0], ![1, 0, 0, 0]]] : Fin 4 → Fin 4 → Fin 4 → ℤ) a b c : F) := by
    intro a b c
    rw [← CliffordAlgebras.map_tensor (Int.castRingHom F), hZ, eq_intCast]
  have h1 : ∀ a, (CliffordAlgebras.basis 1 1 F).repr 1 a = ![1, 0, 0, 0] a := by
    intro a
    rw [CliffordAlgebras.basis_repr]
    fin_cases a <;> simp [StructAlg.basis_apply, show (1 : CliffordAlgebras 1 1 F) =
      StructAlg.basis ⟨0, Nat.two_pow_pos _⟩ from rfl]
  have hN : vars 4 F 0 ^ 2 - vars 4 F 1 ^ 2 + vars 4 F 2 ^ 2 - vars 4 F 3 ^ 2 ≠ 0 := by
    intro h
    have h' : (X 0 ^ 2 - X 1 ^ 2 + X 2 ^ 2 - X 3 ^ 2 : MvPolynomial (Fin 4) F) = 0 := by
      apply IsFractionRing.injective (MvPolynomial (Fin 4) F) (RatFun 4 F)
      simpa [StraightLine.Division.vars] using h
    have := congrArg (eval ![1, 0, 0, 0]) h'
    simp at this
  refine inverseRational_eq_of_mulVec _ _ ?_
  funext o
  simp only [CliffordAlgebras.structureTensor_basis', hT, h1]
  fin_cases o <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> field_simp <;> ring

end Catalogue.Tests.CliffordAlgebraMaps
