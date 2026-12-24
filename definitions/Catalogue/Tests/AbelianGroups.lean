import Catalogue.CyclicGroups
import Catalogue.FinitelyGeneratedAbelianGroups
import Catalogue.FiniteAbelianGroups
import Catalogue.FreeAbelianGroups
import Catalogue.ElementaryAbelianGroups
import Catalogue.CyclicGroupAlgebras
import Catalogue.FiniteAbelianGroupAlgebras
import Catalogue.ElementaryAbelian2GroupAlgebras

/-! Checks of the definitions of O000700 (Cyclic groups), O000701 (Finitely generated abelian groups),
O000702 (Finite abelian groups), O000703 (Free abelian groups), and O000704 (Elementary abelian
groups) against the records: orders, orders of generators, and the groups of the existing group
algebra records O000355, O000356, and O000009. -/

namespace Catalogue.Tests.AbelianGroups

open Catalogue

/-- The sizes `(2, 4)` of the finite abelian group `C_2 × C_4`. -/
def sizes24 : Fin 2 → ℕ := ![2, 4]

instance (i : Fin 2) : NeZero (sizes24 i) := ⟨by fin_cases i <;> decide⟩

/-- The cyclic group `C_6` has six elements. -/
example : Fintype.card (CyclicGroups 6) = 6 := by decide

/-- The generator `g` of `C_6` has order six: `g^6 = 1` while `g^2 ≠ 1` and `g^3 ≠ 1`. -/
example : (Multiplicative.ofAdd (1 : Fin 6)) ^ 6 = 1 ∧ (Multiplicative.ofAdd (1 : Fin 6)) ^ 2 ≠ 1 ∧
    (Multiplicative.ofAdd (1 : Fin 6)) ^ 3 ≠ 1 := by decide

/-- The cyclic group algebra of O000355 is the group algebra of `C_n`. -/
example : CyclicGroupAlgebras 6 ℤ = MonoidAlgebra ℤ (CyclicGroups 6) := rfl

/-- In `ℤ ⊕ ℤ/2 ⊕ ℤ/4`, the generator of `ℤ/4` has order four and the generator of `ℤ` does not
have order dividing five. -/
example :
    let y : FinitelyGeneratedAbelianGroups 1 ![2, 4] := Multiplicative.ofAdd (0, fun i => if i = 1 then 1 else 0)
    let x : FinitelyGeneratedAbelianGroups 1 ![2, 4] := Multiplicative.ofAdd (fun _ => 1, 0)
    y ^ 4 = 1 ∧ y ^ 2 ≠ 1 ∧ x ^ 5 ≠ 1 ∧ x * y = y * x := by decide

/-- The product of the cube of the free generator with the element of order two of `ℤ ⊕ ℤ/2 ⊕ ℤ/4`
has the coordinates `(3, 1, 0)`. -/
example :
    (Multiplicative.ofAdd (fun _ => 1, 0) : FinitelyGeneratedAbelianGroups 1 ![2, 4]) ^ 3 *
      Multiplicative.ofAdd (0, fun i => if i = 0 then 1 else 0) =
      Multiplicative.ofAdd (fun _ => 3, fun i => if i = 0 then 1 else 0) := by decide

/-- The finite abelian group `C_2 × C_4` has eight elements, and every element has order dividing
the exponent four. -/
example : Fintype.card (FiniteAbelianGroups 2 sizes24) = 8 ∧
    ∀ g : FiniteAbelianGroups 2 sizes24, g ^ 4 = 1 := by decide

/-- The finite abelian group algebra of O000356 is the group algebra of `C_{d_1} × ⋯ × C_{d_k}`. -/
example : FiniteAbelianGroupAlgebras 2 sizes24 ℤ = MonoidAlgebra ℤ (FiniteAbelianGroups 2 sizes24) := rfl

/-- In `ℤ^2` the two free generators commute, and the first one has no power `1` up to the fifth. -/
example :
    let x₁ : FreeAbelianGroups 2 := Multiplicative.ofAdd ![1, 0]
    let x₂ : FreeAbelianGroups 2 := Multiplicative.ofAdd ![0, 1]
    x₁ * x₂ = x₂ * x₁ ∧ x₁ ^ 5 ≠ 1 ∧ x₁ * x₂ = Multiplicative.ofAdd ![1, 1] := by decide

/-- The elementary abelian group `C_3^2` has nine elements, all of order dividing three. -/
example : Fintype.card (ElementaryAbelianGroups 3 2) = 9 ∧
    ∀ g : ElementaryAbelianGroups 3 2, g ^ 3 = 1 := by decide

/-- The group algebra of O000009 is the group algebra of `C_2^n`. -/
example : ElementaryAbelian2GroupAlgebras 3 ℤ = MonoidAlgebra ℤ (ElementaryAbelianGroups 2 3) := rfl

end Catalogue.Tests.AbelianGroups
