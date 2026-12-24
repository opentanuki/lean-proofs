import Catalogue.SymmetricGroups
import Catalogue.HyperoctahedralGroups

/-! Checks of the definitions of O000717 (Symmetric groups), O000718 (Wreath products with symmetric
groups), and O000719 (Hyperoctahedral groups): orders and the Coxeter relations of types `A_2` and
`B_2`, computed by hand from the records, and the groups of the algebra records O000357 and O000360. -/

namespace Catalogue.Tests.SymmetricGroupsAndWreathProducts

open Catalogue

/-- The symmetric group `S_4` has twenty-four elements. -/
example : Fintype.card (SymmetricGroups 4) = 24 := by decide

/-- The adjacent transpositions `s_1 = (1 2)` and `s_2 = (2 3)` of `S_3` satisfy `(s_1 s_2)^3 = 1`
and do not commute. -/
example : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ^ 3 = 1 ∧
    Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠ Equiv.swap 1 2 * Equiv.swap 0 1 := by decide

/-- The symmetric group algebra of O000357 is the group algebra of `S_n`. -/
example : SymmetricGroupAlgebras 4 ℤ = MonoidAlgebra ℤ (SymmetricGroups 4) := rfl

/-- The hyperoctahedral group `W(B_2)` has eight elements. -/
example : Fintype.card (HyperoctahedralGroups 2) = 8 := by decide

/-- In `W(B_2)` the transposition `s_1` and the sign change `s_2` of the last coordinate satisfy the
Coxeter relation `(s_1 s_2)^4 = 1` of type `B_2`, while `(s_1 s_2)^2 ≠ 1`. -/
example :
    let s₁ : HyperoctahedralGroups 2 := ⟨1, Equiv.swap 0 1⟩
    let s₂ : HyperoctahedralGroups 2 := ⟨Pi.mulSingle 1 (Multiplicative.ofAdd 1), 1⟩
    s₁ ^ 2 = 1 ∧ s₂ ^ 2 = 1 ∧ (s₁ * s₂) ^ 4 = 1 ∧ (s₁ * s₂) ^ 2 ≠ 1 := by decide

/-- The wreath product group algebra of O000360 for `G = C_2` is the group algebra of `W(B_n)`. -/
example : WreathProductGroupAlgebras (CyclicGroups 2) 3 ℤ = MonoidAlgebra ℤ (HyperoctahedralGroups 3) :=
  rfl

end Catalogue.Tests.SymmetricGroupsAndWreathProducts
