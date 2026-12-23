import Catalogue.ConformalGeometricAlgebra

/-! Checks of the inverse formula of conformal geometric algebra against the record M001621, at a
sample element `x` over `ℚ`. The intermediate values `y₁ = x̄ x̂`, `y = y₁ x̃`, `w = x y`,
`D(x) = ⟨w m(w)⟩_0 = 19024`, and `z = y m(w)`, and the inverse `D(x)⁻¹ z`, are computed outside Lean
from the record's formula; each product is checked as a separate declaration. -/

namespace Catalogue.Tests.ConformalGeometricAlgebraInverse

open Catalogue OpenTanuki Module

/-- The sample element `x`. -/
abbrev x : ConformalGeometricAlgebra ℚ := StructAlg.equivFun.symm fun k => ((![3, 1, -1, 1, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1] : Fin 32 → ℤ) k : ℚ)

/-- The product `x̄ x̂`. -/
abbrev y₁ : ConformalGeometricAlgebra ℚ := StructAlg.equivFun.symm fun k => ((![18, -8, 4, 0, -16, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, -6, -4, 0, 0, 0, 0, 0, 0, -6, 0, 0, 0, 6, 0, 2, 2, -10] : Fin 32 → ℤ) k : ℚ)

/-- The product `x̄ x̂ x̃`. -/
abbrev y : ConformalGeometricAlgebra ℚ := StructAlg.equivFun.symm fun k => ((![20, -4, 4, 24, -18, 10, 10, -30, 8, -4, 0, 10, -14, 4, 4, -18, 8, -4, 0, 10, -14, 4, 4, -18, 4, -6, -2, -18, -14, -6, -14, 4] : Fin 32 → ℤ) k : ℚ)

/-- The product `w = x x̄ x̂ x̃`. -/
abbrev w : ConformalGeometricAlgebra ℚ := StructAlg.equivFun.symm fun k => ((![44, 16, 16, 0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, -24, 32, 0, 0, 0, 0, 0, 0, -24, 0, 0, 0, -120, 0, -40, -40, 0] : Fin 32 → ℤ) k : ℚ)

/-- The product `x̄ x̂ x̃ m(w)`. -/
abbrev z : ConformalGeometricAlgebra ℚ := StructAlg.equivFun.symm fun k => ((![3840, -240, 240, 1344, -1272, 792, 792, -3160, -928, 752, -480, -104, 376, 272, -208, -1160, -928, 752, -480, -104, 376, 272, -208, -1160, -3376, 1400, -1400, 1672, 2664, 136, 136, -2176] : Fin 32 → ℤ) k : ℚ)

theorem step₁ : cliffordConjugation 4 1 ℚ x * cliffordGradeInvolution 4 1 ℚ x = y₁ := by
  have hc := fun u : ConformalGeometricAlgebra ℚ => StructAlg.ext fun a => cliffordConjugation_apply u a
  have hg := fun u : ConformalGeometricAlgebra ℚ => StructAlg.ext fun a => cliffordGradeInvolution_apply u a
  rw [hc, hg]
  apply StructAlg.equivFun.injective
  decide +kernel

theorem step₂ : y₁ * cliffordReversion 4 1 ℚ x = y := by
  have hr := fun u : ConformalGeometricAlgebra ℚ => StructAlg.ext fun a => CliffordAlgebras.cliffordReversion_apply u a
  rw [hr]
  apply StructAlg.equivFun.injective
  decide +kernel

theorem step₃ : x * y = w := by
  apply StructAlg.equivFun.injective
  decide +kernel

theorem step₄ : (w * ConformalGeometricAlgebra.negateGradesOneFour ℚ w) 0 = 19024 := by
  decide +kernel

theorem step₅ : y * ConformalGeometricAlgebra.negateGradesOneFour ℚ w = z := by
  apply StructAlg.equivFun.injective
  decide +kernel

example : StructAlg.equivFun (ConformalGeometricAlgebra.inverseFormula ℚ x) = ![(240 / 1189 : ℚ), (-15 / 1189 : ℚ), (15 / 1189 : ℚ), (84 / 1189 : ℚ), (-159 / 2378 : ℚ), (99 / 2378 : ℚ), (99 / 2378 : ℚ), (-395 / 2378 : ℚ), (-2 / 41 : ℚ), (47 / 1189 : ℚ), (-30 / 1189 : ℚ), (-13 / 2378 : ℚ), (47 / 2378 : ℚ), (17 / 1189 : ℚ), (-13 / 1189 : ℚ), (-5 / 82 : ℚ), (-2 / 41 : ℚ), (47 / 1189 : ℚ), (-30 / 1189 : ℚ), (-13 / 2378 : ℚ), (47 / 2378 : ℚ), (17 / 1189 : ℚ), (-13 / 1189 : ℚ), (-5 / 82 : ℚ), (-211 / 1189 : ℚ), (175 / 2378 : ℚ), (-175 / 2378 : ℚ), (209 / 2378 : ℚ), (333 / 2378 : ℚ), (17 / 2378 : ℚ), (17 / 2378 : ℚ), (-136 / 1189 : ℚ)] := by
  rw [ConformalGeometricAlgebra.inverseFormula_eq_of step₁ step₂ step₃ step₄ step₅]
  decide +kernel

end Catalogue.Tests.ConformalGeometricAlgebraInverse
