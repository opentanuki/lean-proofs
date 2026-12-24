import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Signed words in a finite ordered set of generators. -/

namespace OpenTanuki.GroupTheory

/-- A word in finitely many generators, with `true` marking a positive letter. -/
abbrev GroupWord (r : ℕ) := List (Fin r × Bool)

/-- Evaluate a word at the specified images of the generators. -/
def wordValue {r : ℕ} {G : Type*} [Group G] (images : Fin r → G) (w : GroupWord r) : G :=
  (w.map fun x => cond x.2 (images x.1) (images x.1)⁻¹).prod

end OpenTanuki.GroupTheory
