import Catalogue.Basic
import OpenTanuki.Catalogue.IntTables

/-! The Jordan spin factors and their maps: O000232 (Jordan spin factors), M000482 (Jordan spin
factor product), M000734 (Jordan spin factor squaring), and M001558 (Jordan spin factor
determinant).

The spin factor `J(F^m) := F ⊕ F^m` is given by its structure constants in the basis
`(1, 0), (0, e_1), …, (0, e_m)`, the library's tensor `Tensor.spinFactor`. Its polynomial maps
take as variables the coordinates `x_0, x_1, …, x_m` of their input in this basis. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module

/-- The Jordan spin factor `J(F^m) := F ⊕ F^m` over a field `F`, with the product
`(a, u) ∘ (b, v) := (ab + u · v, av + bu)`. -/
abbrev JordanSpinFactors (m : ℕ) (F : Type*) [Field F] : Type _ :=
  StructAlg F (Tensor.spinFactor F m)

/-- The basis `(1, 0), (0, e_1), …, (0, e_m)` of `J(F^m)`. -/
noncomputable def JordanSpinFactors.basis (m : ℕ) (F : Type*) [Field F] :
    Basis (Fin (m + 1)) F (JordanSpinFactors m F) :=
  StructAlg.basis

/-- The product of `J(F^m)`, the bilinear map `(x, y) ↦ x ∘ y`. -/
noncomputable def jordanSpinFactorProduct (m : ℕ) (F : Type*) [Field F] :
    JordanSpinFactors m F →ₗ[F] JordanSpinFactors m F →ₗ[F] JordanSpinFactors m F :=
  LinearMap.mul F (JordanSpinFactors m F)

/-- Squaring in `J(F^m)`, `x ↦ x ∘ x = (a^2 + u · u, 2au)` for `x = (a, u)`: the coordinates of
`x ∘ x` as polynomials in the coordinates of `x`. -/
noncomputable def jordanSpinFactorSquaring (m : ℕ) (F : Type*) [Field F] :
    Fin (m + 1) → MvPolynomial (Fin (m + 1)) F :=
  diagonalPolynomial (JordanSpinFactors.basis m F) (JordanSpinFactors.basis m F)
    (LinearMap.mul F (JordanSpinFactors m F))

/-- The determinant `det(x) := x_0^2 - x̄ · x̄` of `x = (x_0, x̄)` in `J(F^m)`, in the coordinates
`x_0, x_1, …, x_m`. The record assumes that the characteristic of `F` is not 2, where this is
the constant term of the generic minimal polynomial; the formula is defined over every field and
agrees with the record under that condition. -/
noncomputable def jordanSpinFactorDeterminant (m : ℕ) (F : Type*) [Field F] :
    Fin 1 → MvPolynomial (Fin (m + 1)) F :=
  fun _ => X 0 ^ 2 - ∑ i : Fin m, X i.succ ^ 2

end Catalogue
