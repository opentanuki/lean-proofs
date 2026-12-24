import Catalogue.CoxeterGroupsOfTypeD
import Catalogue.ComplexReflectionGroups
import Catalogue.CoxeterGroupE6
import Catalogue.CoxeterGroupE7
import Catalogue.CoxeterGroupE8
import Catalogue.CoxeterGroupF4
import Catalogue.CoxeterGroupG2
import Catalogue.CoxeterGroupH3
import Catalogue.CoxeterGroupH4

/-! Checks of the definitions of O000720 (Coxeter groups of type D), O000728 (Complex reflection
groups G(m, p, n)), and O000721-O000727 (the exceptional Coxeter groups) against the records: the
orders `|W(D_3)| = 24`, `|G(4, 2, 2)| = 16`, and `|G(3, 3, 2)| = 6` from the record formulas, and the
entries of the Coxeter matrices of the records, with the generators numbered from `0`. -/

namespace Catalogue.Tests.ReflectionGroups

open Catalogue

instance : Fact (2 ∣ 4) := ⟨by norm_num⟩
instance : Fact (3 ∣ 3) := ⟨dvd_refl 3⟩

/-- The group `W(D_3)` has `2^2 · 3! = 24` elements. -/
example : Fintype.card (CoxeterGroupsOfTypeD 3) = 24 := by decide

/-- The element of `W(B_3)` that swaps the last two coordinates and changes both of their signs lies in
`W(D_3)`, while the sign change of the last coordinate alone does not. -/
example :
    (⟨fun i => if i = 0 then 1 else Multiplicative.ofAdd 1, Equiv.swap 1 2⟩ : HyperoctahedralGroups 3) ∈
      CoxeterGroupsOfTypeD.evenSigns 3 ∧
    (⟨Pi.mulSingle 2 (Multiplicative.ofAdd 1), 1⟩ : HyperoctahedralGroups 3) ∉
      CoxeterGroupsOfTypeD.evenSigns 3 := by decide

/-- The group `G(4, 2, 2)` has `4^2 · 2!/2 = 16` elements and `G(3, 3, 2)` has `3^2 · 2!/3 = 6`. -/
example : Fintype.card (ComplexReflectionGroups 4 2 2) = 16 ∧
    Fintype.card (ComplexReflectionGroups 3 3 2) = 6 := by decide

/-- The Coxeter matrix of type `E_6` has `m_{13} = m_{34} = m_{45} = m_{56} = m_{24} = 3` and no other
entry `3` off the diagonal, and all its other off-diagonal entries are `2`. -/
example : CoxeterMatrix.E₆ 0 2 = 3 ∧ CoxeterMatrix.E₆ 2 3 = 3 ∧ CoxeterMatrix.E₆ 3 4 = 3 ∧
    CoxeterMatrix.E₆ 4 5 = 3 ∧ CoxeterMatrix.E₆ 1 3 = 3 ∧
    (Finset.univ.filter fun p : Fin 6 × Fin 6 => CoxeterMatrix.E₆ p.1 p.2 = 3).card = 10 ∧
    (Finset.univ.filter fun p : Fin 6 × Fin 6 => CoxeterMatrix.E₆ p.1 p.2 = 2).card = 20 := by decide

/-- The Coxeter matrices of types `E_7` and `E_8` extend that of `E_6` by `m_{67} = 3` and
`m_{78} = 3`, with seven and eight entries `3` above the diagonal. -/
example : CoxeterMatrix.E₇ 5 6 = 3 ∧ CoxeterMatrix.E₈ 6 7 = 3 ∧ CoxeterMatrix.E₈ 1 3 = 3 ∧
    (Finset.univ.filter fun p : Fin 7 × Fin 7 => CoxeterMatrix.E₇ p.1 p.2 = 3).card = 12 ∧
    (Finset.univ.filter fun p : Fin 8 × Fin 8 => CoxeterMatrix.E₈ p.1 p.2 = 3).card = 14 := by decide

/-- The Coxeter matrices of types `F_4`, `G_2`, `H_3`, and `H_4` have the labels of the records:
`m_{12} = m_{34} = 3` and `m_{23} = 4` for `F_4`, `m_{12} = 6` for `G_2`, `m_{12} = 3` and
`m_{23} = 5` for `H_3`, and `m_{12} = m_{23} = 3` and `m_{34} = 5` for `H_4`. -/
example : CoxeterMatrix.F₄ 0 1 = 3 ∧ CoxeterMatrix.F₄ 1 2 = 4 ∧ CoxeterMatrix.F₄ 2 3 = 3 ∧
    CoxeterMatrix.F₄ 0 2 = 2 ∧ CoxeterMatrix.G₂ 0 1 = 6 ∧ CoxeterMatrix.H₃ 0 1 = 3 ∧
    CoxeterMatrix.H₃ 1 2 = 5 ∧ CoxeterMatrix.H₃ 0 2 = 2 ∧ CoxeterMatrix.H₄ 0 1 = 3 ∧
    CoxeterMatrix.H₄ 1 2 = 3 ∧ CoxeterMatrix.H₄ 2 3 = 5 ∧ CoxeterMatrix.H₄ 0 3 = 2 := by decide

end Catalogue.Tests.ReflectionGroups
