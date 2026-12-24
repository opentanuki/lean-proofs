import Catalogue.Basic
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-! The quadratic orders and their conjugation: O000958 (Quadratic orders) and M003104 (Quadratic
order conjugation).

The order `𝒪_D` of discriminant `D` is Mathlib's `QuadraticAlgebra ℤ m σ` with `σ := D mod 4` and
`m := (D - σ)/4`, the free `ℤ`-module with basis `1, ω` and `ω^2 = σω + m`. The record asks for a
nonsquare `D` congruent to `0` or `1` modulo `4`, which makes `σ ∈ {0, 1}` and `ω = (σ + √D)/2`;
the definitions accept every integer `D`. Its multiplication, squaring, norm, and trace are those
of `Catalogue.UnivariatePolynomialQuotients` for `x^2 - σx - m` over `ℤ`. -/

namespace Catalogue

open Module

/-- The quadratic order `𝒪_D := ℤ[ω]` with `ω^2 = σω + m`, where `σ := D mod 4` and
`m := (D - σ)/4`. -/
abbrev QuadraticOrders (D : ℤ) : Type :=
  QuadraticAlgebra ℤ ((D - D % 4) / 4) (D % 4)

/-- The basis `1, ω` of `𝒪_D`. -/
noncomputable def QuadraticOrders.basis (D : ℤ) : Basis (Fin 2) ℤ (QuadraticOrders D) :=
  QuadraticAlgebra.basis _ _

/-- Quadratic order conjugation `a + bω ↦ (a + σb) - bω`, Mathlib's quadratic involution `star`,
which sends `ω` to `σ - ω`, as a linear map over `ℤ`. -/
def quadraticOrderConjugation (D : ℤ) : QuadraticOrders D →ₗ[ℤ] QuadraticOrders D where
  toFun := star
  map_add' := star_add
  map_smul' c z := by
    ext <;> simp [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]

end Catalogue
