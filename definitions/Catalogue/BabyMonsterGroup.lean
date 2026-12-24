import Catalogue.MonsterGroup
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.SetTheory.Cardinal.Finite

/-! O000543 (Baby Monster group). The Monster `𝕄` has two classes of involutions, `2A` and `2B`; the
centralizer of an involution `t` of class `2A` is a double cover `2 · 𝔹` of order `2|𝔹|` with
center `{1, t}`, while an involution of class `2B` has a centralizer of the different order
`2^25 |Co_1|`. The Baby Monster is the quotient `𝔹 := C_𝕄(t) / Z(C_𝕄(t))` for any involution `t`
of `𝕄` whose centralizer has order `2|𝔹|`; all such involutions are conjugate, so the quotient does
not depend on the choice up to isomorphism. Lean chooses `t` by Hilbert's epsilon operator from the
Monster of `Catalogue.MonsterGroup`; that such an involution exists, and that the quotient is the
Baby Monster, are theorems of the literature that are not formalized. -/

namespace Catalogue

namespace BabyMonsterGroup

/-- The order `|𝔹| = 4154781481226426191177580544000000` of the Baby Monster. -/
def order : ℕ := 4154781481226426191177580544000000

/-- An involution `t` of the Monster whose centralizer has order `2|𝔹|`, chosen by Hilbert's
epsilon operator. -/
noncomputable def involution : MonsterGroup :=
  Classical.epsilon fun t : MonsterGroup =>
    t ^ 2 = 1 ∧ t ≠ 1 ∧ Nat.card (Subgroup.centralizer ({t} : Set MonsterGroup)) = 2 * order

/-- The centralizer `C_𝕄(t)` of the chosen involution `t` in the Monster. -/
abbrev Centralizer : Type := ↥(Subgroup.centralizer ({involution} : Set MonsterGroup))

end BabyMonsterGroup

/-- The Baby Monster `𝔹 := C_𝕄(t) / Z(C_𝕄(t))`, for the chosen involution `t` of the Monster whose
centralizer has order `2|𝔹|`. -/
abbrev BabyMonsterGroup : Type :=
  BabyMonsterGroup.Centralizer ⧸ Subgroup.center BabyMonsterGroup.Centralizer

end Catalogue
