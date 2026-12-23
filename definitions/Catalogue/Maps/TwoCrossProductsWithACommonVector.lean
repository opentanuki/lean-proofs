import Catalogue.Basic
import Mathlib.LinearAlgebra.CrossProduct

/-! Two cross products with a common vector: M000219 (Two cross products with a common vector).

The map sends a vector `u ∈ R^3` and a pair `(v, w)` of vectors, given by the six coordinates
`v₁, v₂, v₃, w₁, w₂, w₃`, to the pair `(u ⨯₃ v, u ⨯₃ w)`, given by its six coordinates in the same
order, where `⨯₃` is Mathlib's cross product
`x ⨯₃ y = (x₂y₃ - x₃y₂, x₃y₁ - x₁y₃, x₁y₂ - x₂y₁)`. -/

namespace Catalogue

open Matrix

/-- The two cross products `(u, (v, w)) ↦ (u ⨯₃ v, u ⨯₃ w)` with a common vector `u`, on the
coordinates `v₁, v₂, v₃, w₁, w₂, w₃` of the pair `(v, w)` and with the output coordinates in the
same order. -/
def twoCrossProductsWithACommonVector (R : Type*) [CommRing R] :
    (Fin 3 → R) →ₗ[R] (Fin 6 → R) →ₗ[R] (Fin 6 → R) :=
  LinearMap.mk₂ R (fun u vw =>
    let a := u ⨯₃ ![vw 0, vw 1, vw 2]
    let b := u ⨯₃ ![vw 3, vw 4, vw 5]
    ![a 0, a 1, a 2, b 0, b 1, b 2])
    (fun u u' vw => by ext k; fin_cases k <;> simp [cross_apply])
    (fun c u vw => by ext k; fin_cases k <;> simp [cross_apply])
    (fun u vw vw' => by ext k; fin_cases k <;> simp [cross_apply] <;> ring)
    (fun c u vw => by ext k; fin_cases k <;> simp [cross_apply] <;> ring)

end Catalogue
