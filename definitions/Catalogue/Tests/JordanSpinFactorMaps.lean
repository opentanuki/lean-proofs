import Catalogue.Maps.JordanSpinFactorTrace
import Catalogue.Maps.JordanSpinFactorAssociator
import Catalogue.Maps.JordanSpinFactorTripleProduct
import Catalogue.Maps.JordanSpinFactorQuadraticRepresentation
import Catalogue.Maps.JordanSpinFactorInverse

/-! Checks of the maps of the Jordan spin factors against the records M001557, M000735, M000737,
M000736, and M001559, for `m = 2` and `m = 3`. The expected values were computed outside Lean from
the product `(a, u) ∘ (b, v) = (ab + u · v, av + bu)` and the records' formulas: the trace `2 x_0`,
the associator `(x ∘ y) ∘ z - x ∘ (y ∘ z)`, the triple product `(x ∘ y) ∘ z + x ∘ (y ∘ z) - (x ∘ z)
∘ y`, and the quadratic representation `2x ∘ (x ∘ y) - x^2 ∘ y`, at `x := (3, 2, -1)`, `y := (1, -2,
4)`, and `z := (2, 1, 1)` over `ℚ`, and the same for `m = 3`. The inverse is checked by the identity
`x ∘ x⁻¹ = e` for the generic element over every field, for `m = 2` and `m = 3`. -/

namespace Catalogue.Tests.JordanSpinFactorMaps

open Catalogue OpenTanuki MvPolynomial Module
open StraightLine.Division (vars RatFun)

/-- The element `x`. -/
def x : JordanSpinFactors 2 ℚ := ![3, 2, -1]

/-- The element `y`. -/
def y : JordanSpinFactors 2 ℚ := ![1, -2, 4]

/-- The element `z`. -/
def z : JordanSpinFactors 2 ℚ := ![2, 1, 1]

example : jordanSpinFactorTrace 2 ℚ x = ![6] := by
  decide +kernel

example : StructAlg.equivFun (jordanSpinFactorAssociator 2 ℚ x y z) = ![0, -12, -6] := by
  decide +kernel

example : StructAlg.equivFun (jordanSpinFactorTripleProduct 2 ℚ x y z) = ![-3, -7, 11] := by
  decide +kernel

example (k : Fin 3) : eval (Fin.append x y) (jordanSpinFactorQuadraticRepresentation 2 ℚ k) =
    (![-34, -28, 26] : Fin 3 → ℚ) k := by
  rw [show (![-34, -28, 26] : Fin 3 → ℚ) =
    StructAlg.equivFun ((2 : ℚ) • (x * (x * y)) - x * x * y) by decide +kernel]
  exact StructAlg.eval_quadraticRepresentationPolynomial x y k

/-! The same maps for `m = 3`, at `x' := (3, 2, -1, 5)`, `y' := (1, -2, 4, 1)`, and
`z' := (2, 1, 1, -3)`. -/

/-- The element `x'`. -/
def x' : JordanSpinFactors 3 ℚ := ![3, 2, -1, 5]

/-- The element `y'`. -/
def y' : JordanSpinFactors 3 ℚ := ![1, -2, 4, 1]

/-- The element `z'`. -/
def z' : JordanSpinFactors 3 ℚ := ![2, 1, 1, -3]

example : jordanSpinFactorTrace 3 ℚ x' = ![6] := by
  decide +kernel

example : StructAlg.equivFun (jordanSpinFactorAssociator 3 ℚ x' y' z') = ![0, -1, -4, 14] := by
  decide +kernel

example : StructAlg.equivFun (jordanSpinFactorTripleProduct 3 ℚ x' y' z') =
    ![-17, -38, 79, 25] := by
  decide +kernel

example (k : Fin 4) : eval (Fin.append x' y') (jordanSpinFactorQuadraticRepresentation 3 ℚ k) =
    (![21, 42, -84, -21] : Fin 4 → ℚ) k := by
  rw [show (![21, 42, -84, -21] : Fin 4 → ℚ) =
    StructAlg.equivFun ((2 : ℚ) • (x' * (x' * y')) - x' * x' * y') by decide +kernel]
  exact StructAlg.eval_quadraticRepresentationPolynomial x' y' k

/-! The generic element `x = (x_0, x_1, x_2)` times its inverse is the identity `e = (1, 0, 0)`:
`∑ i j, T i j k x_i (x⁻¹)_j = δ_k0`. -/

example (F : Type*) [Field F] (k : Fin 3) :
    ∑ i, ∑ j, Tensor.spinFactor (RatFun 3 F) 2 i j k * vars 3 F i * jordanSpinFactorInverse 2 F j =
      if k = 0 then 1 else 0 := by
  have hD : vars 3 F 0 ^ 2 - (vars 3 F 1 ^ 2 + vars 3 F 2 ^ 2) ≠ 0 := by
    intro h
    have h' : (X 0 ^ 2 - (X 1 ^ 2 + X 2 ^ 2) : MvPolynomial (Fin 3) F) = 0 := by
      apply IsFractionRing.injective (MvPolynomial (Fin 3) F) (RatFun 3 F)
      simpa [StraightLine.Division.vars] using h
    have := congrArg (eval ![1, 0, 0]) h'
    simp at this
  fin_cases k <;>
    simp [Tensor.spinFactor, Fin.sum_univ_three, jordanSpinFactorInverse, Fin.sum_univ_two] <;>
    field_simp <;> ring

/-! The generic element `x = (x_0, x_1, x_2, x_3)` times its inverse is the identity `e = (1, 0, 0,
0)`:
`∑ i j, T i j k x_i (x⁻¹)_j = δ_k0`. -/

example (F : Type*) [Field F] (k : Fin 4) :
    ∑ i, ∑ j, Tensor.spinFactor (RatFun 4 F) 3 i j k * vars 4 F i * jordanSpinFactorInverse 3 F j =
      if k = 0 then 1 else 0 := by
  have hD : vars 4 F 0 ^ 2 - (vars 4 F 1 ^ 2 + vars 4 F 2 ^ 2 + vars 4 F 3 ^ 2) ≠ 0 := by
    intro h
    have h' : (X 0 ^ 2 - (X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2) : MvPolynomial (Fin 4) F) = 0 := by
      apply IsFractionRing.injective (MvPolynomial (Fin 4) F) (RatFun 4 F)
      simpa [StraightLine.Division.vars] using h
    have := congrArg (eval ![1, 0, 0, 0]) h'
    simp at this
  fin_cases k <;>
    simp [Tensor.spinFactor, Fin.sum_univ_four, jordanSpinFactorInverse, Fin.sum_univ_three] <;>
    field_simp <;> ring

end Catalogue.Tests.JordanSpinFactorMaps
