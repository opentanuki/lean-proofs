import Catalogue.MetacyclicGroups
import Catalogue.SemidihedralGroups
import Catalogue.ModularPGroups
import Catalogue.GeneralizedDihedralGroups
import Catalogue.ExtraspecialGroups
import Catalogue.HeisenbergGroupsOverFiniteFields

/-! Checks of the definitions of O000714 (Metacyclic groups), O000709 (Semidihedral groups), O000710
(Modular p-groups), O000706 (Generalized dihedral groups), O000711 (Extraspecial groups), and O000712
(Heisenberg groups over finite fields) against the records, with values computed independently in
GAP, the computer algebra system for computational group theory: orders, the defining relations,
centers, and the numbers of solutions of `g^2 = 1`. -/

namespace Catalogue.Tests.PGroupsAndMetacyclicGroups

open Catalogue

instance : Fact (((5 : ℕ) : ZMod 6) ^ 2 = 1) := ⟨by decide⟩
instance : Fact (((3 : ℕ) : ZMod 6) * ((5 : ℕ) : ZMod 6) = ((3 : ℕ) : ZMod 6)) := ⟨by decide⟩
instance : Fact (4 ≤ 4) := ⟨le_refl 4⟩
instance : Fact (3 ≤ 4) := ⟨by norm_num⟩

/-- The metacyclic group with `m = 6`, `n = 2`, `r = 5`, `t = 3` is the dicyclic group `Dic_3`: it has
twelve elements, `b^2 = a^3`, `b a b⁻¹ = a^5`, and two solutions of `g^2 = 1`. -/
example : Fintype.card (MetacyclicGroups 6 2 5 3) = 12 ∧
    (⟨0, 1⟩ : MetacyclicGroups 6 2 5 3) * ⟨0, 1⟩ = ⟨3, 0⟩ ∧
    (⟨0, 1⟩ : MetacyclicGroups 6 2 5 3) * ⟨1, 0⟩ * (⟨0, 1⟩)⁻¹ = ⟨5, 0⟩ ∧
    (Finset.univ.filter fun g : MetacyclicGroups 6 2 5 3 => g ^ 2 = 1).card = 2 := by decide

/-- The semidihedral group `SD_16` has sixteen elements, a center of order two, and six solutions of
`g^2 = 1`. -/
example : Fintype.card (SemidihedralGroups 4) = 16 ∧
    (Finset.univ.filter fun g : SemidihedralGroups 4 => ∀ h, g * h = h * g).card = 2 ∧
    (Finset.univ.filter fun g : SemidihedralGroups 4 => g ^ 2 = 1).card = 6 := by decide

/-- The modular group `M_16` has sixteen elements, a center of order four, and four solutions of
`g^2 = 1`. -/
example : Fintype.card (ModularPGroups 2 4) = 16 ∧
    (Finset.univ.filter fun g : ModularPGroups 2 4 => ∀ h, g * h = h * g).card = 4 ∧
    (Finset.univ.filter fun g : ModularPGroups 2 4 => g ^ 2 = 1).card = 4 := by decide

/-- The generalized dihedral group of `C_4` is the dihedral group of order eight, with six solutions
of `g^2 = 1`, while that of `C_2 × C_2` is abelian of order eight. -/
example : Fintype.card (GeneralizedDihedralGroups (ZMod 4)) = 8 ∧
    (Finset.univ.filter fun g : GeneralizedDihedralGroups (ZMod 4) => g ^ 2 = 1).card = 6 ∧
    ∀ g h : GeneralizedDihedralGroups (ZMod 2 × ZMod 2), g * h = h * g := by decide

/-- The extraspecial groups `2^{1+4}_+` and `2^{1+4}_-` of order `32` have `20` and `12` solutions of
`g^2 = 1`. -/
example : Fintype.card (ExtraspecialGroups 2 2 false) = 32 ∧
    (Finset.univ.filter fun g : ExtraspecialGroups 2 2 false => g ^ 2 = 1).card = 20 ∧
    (Finset.univ.filter fun g : ExtraspecialGroups 2 2 true => g ^ 2 = 1).card = 12 := by
  decide +kernel

/-- The extraspecial group `3^{1+2}_+` has exponent three, while `3^{1+2}_-` has an element of order
nine, and both have a center of order three. -/
example : (∀ g : ExtraspecialGroups 3 1 false, g ^ 3 = 1) ∧
    (⟨1, 0, 0⟩ : ExtraspecialGroups 3 1 true) ^ 3 = ⟨0, 0, 1⟩ ∧
    (Finset.univ.filter fun g : ExtraspecialGroups 3 1 true => ∀ h, g * h = h * g).card = 3 := by
  decide +kernel

/-- The Heisenberg group `H_3(𝔽_2)` is the dihedral group of order eight, with six solutions of
`g^2 = 1`, and `H_3(𝔽_3)` has order `27` and exponent three. -/
example : (Finset.univ.filter fun g : HeisenbergGroupsOverFiniteFields 1 (ZMod 2) => g ^ 2 = 1).card = 6 ∧
    Fintype.card (HeisenbergGroupsOverFiniteFields 1 (ZMod 3)) = 27 ∧
    ∀ g : HeisenbergGroupsOverFiniteFields 1 (ZMod 3), g ^ 3 = 1 := by decide +kernel

end Catalogue.Tests.PGroupsAndMetacyclicGroups
