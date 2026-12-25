import Catalogue.Properties.CoxeterGroupG2
import Catalogue.Properties.Characters.DihedralGroups

/-! The complex characters of the Coxeter group `W(G_2)` of record O000725. The group is the
dihedral group `D_6` of order twelve (`CoxeterGroupG2.dihedralEquiv`), so it has `6` conjugacy
classes, `4` linear characters, and `2` characters of degree `2`. -/

namespace Catalogue.CoxeterGroupG2

open OpenTanuki.RepresentationTheory

/-- The Coxeter group `W(G_2)` of order twelve has `6` conjugacy classes, and its irreducible
complex characters are `4` of degree `1` and `2` of degree `2`. -/
theorem characterData :
    CharacterData CoxeterGroupG2 6 (Multiset.replicate 4 1 + Multiset.replicate 2 2) := by
  have h := DihedralGroups.characterData_of_even 6 ⟨3, rfl⟩
  have e1 : (6 + 6) / 2 = 6 := rfl
  have e2 : (6 - 2) / 2 = 2 := rfl
  rw [e1, e2] at h
  exact h.congr dihedralEquiv.symm

end Catalogue.CoxeterGroupG2
