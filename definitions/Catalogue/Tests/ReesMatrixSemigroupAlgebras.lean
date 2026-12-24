import Catalogue.ReesMatrixSemigroupAlgebras
import Catalogue.RectangularBands
import Mathlib.Data.ZMod.Defs

/-! Checks of the definitions of the Rees matrix semigroups, their algebras, and the rectangular
bands against the records O000641, O000642, and O000643, with values computed outside Lean from
the products `(i, g, λ)(j, h, μ) = (i, g p_{λ j} h, μ)` and `(i, λ)(j, μ) = (i, μ)`: products in
`𝓜[ℤ/3; 2, 2; P]` and positions in its lexicographic listing. -/

namespace Catalogue.Tests.ReesMatrixSemigroupAlgebras

open Catalogue

/-- The group `ℤ/3`, written multiplicatively. -/
abbrev G := Multiplicative (ZMod 3)

/-- The element `ofAdd a` of `G`. -/
abbrev g (a : ZMod 3) : G := Multiplicative.ofAdd a

/-- The sandwich matrix `P = (p_{λ i})` with rows `(0, 1)` and `(2, 0)`, written additively. -/
def P : Matrix (Fin 2) (Fin 2) G := fun l i => g (![![0, 1], ![2, 0]] l i)

/-- The enumeration of `G` by `0, 1, 2`. -/
def e : G ≃ Fin 3 := Multiplicative.toAdd

/-- Three products in `𝓜[ℤ/3; 2, 2; P]`. -/
example : (⟨0, g 1, 1⟩ * ⟨1, g 2, 0⟩ : ReesMatrixSemigroups G 2 2 P) = ⟨0, g 0, 0⟩ ∧
    (⟨1, g 0, 0⟩ * ⟨0, g 1, 1⟩ : ReesMatrixSemigroups G 2 2 P) = ⟨1, g 1, 1⟩ ∧
    (⟨1, g 2, 1⟩ * ⟨0, g 2, 0⟩ : ReesMatrixSemigroups G 2 2 P) = ⟨1, g 0, 0⟩ := by
  decide

/-- In the lexicographic listing, `(1, 2, 0)` is at position `10` and `(0, 1, 1)` at `3`. -/
example : (ReesMatrixSemigroupAlgebras.equivFin (P := P) e ⟨1, g 2, 0⟩ : ℕ) = 10 ∧
    (ReesMatrixSemigroupAlgebras.equivFin (P := P) e ⟨0, g 1, 1⟩ : ℕ) = 3 := by
  decide

/-- In the rectangular band `Fin 3 × Fin 2`, `(1, 0)(2, 1) = (1, 1)`. -/
example : (⟨1, 0⟩ * ⟨2, 1⟩ : RectangularBands 3 2) = ⟨1, 1⟩ := by
  decide

/-- The rectangular band `Fin 3 × Fin 2` has six elements. -/
example : Fintype.card (RectangularBands 3 2) = 6 := by
  decide

end Catalogue.Tests.ReesMatrixSemigroupAlgebras
