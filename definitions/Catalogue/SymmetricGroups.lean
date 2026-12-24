import Mathlib.GroupTheory.Perm.Basic

/-! O000717 (Symmetric groups). The symmetric group `S_n` is the group of all permutations of `n`
letters, here the points `0, …, n - 1`, with the product `στ` applying `τ` first. In Lean it is
Mathlib's `Equiv.Perm (Fin n)`, the group of the symmetric group algebras of record O000357. -/

namespace Catalogue

/-- The symmetric group `S_n` of the permutations of the points `0, …, n - 1`, as Mathlib's
`Equiv.Perm (Fin n)`, with the product `στ` applying `τ` first. -/
abbrev SymmetricGroups (n : ℕ) : Type := Equiv.Perm (Fin n)

end Catalogue
