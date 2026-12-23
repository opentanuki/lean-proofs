import Catalogue.JordanSpinFactors

/-! The inverse of the Jordan spin factors: M001559 (Jordan spin factor inverse). -/

namespace Catalogue

open OpenTanuki Module

/-- The inverse `x⁻¹ := det(x)⁻¹ (x_0, -x̄) = (tr(x) e - x) / det(x)` of `x = (x_0, x̄)` in the spin
factor `J(F^m)`, with `tr(x) := 2 x_0` and `det(x) := x_0^2 - x̄ · x̄`: its coordinates in the basis
`(1, 0), (0, e_1), …, (0, e_m)` as rational functions of the coordinates `x_0, x_1, …, x_m` of `x`
over a field `F`. The record assumes that the characteristic of `F` is not `2`; the definition is
stated over every field and agrees with the record under that condition. -/
noncomputable def jordanSpinFactorInverse (m : ℕ) (F : Type*) [Field F] :
    Fin (m + 1) → StraightLine.Division.RatFun (m + 1) F :=
  let x := StraightLine.Division.vars (m + 1) F
  let D := x 0 ^ 2 - ∑ i : Fin m, x i.succ ^ 2
  fun k => (if k = 0 then x 0 else -x k) / D

end Catalogue
