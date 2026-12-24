import Mathlib.GroupTheory.SpecificGroups.Alternating

/-! O000501 (Alternating groups). The alternating group `A_n` is the subgroup of the even
permutations of the symmetric group `S_n`, here of the permutations of `Fin n`, the points
`0, …, n - 1`, with the product `στ` applying `τ` first. In Lean it is Mathlib's
`alternatingGroup (Fin n)`. -/

namespace Catalogue

/-- The alternating group `A_n`: the even permutations of the points `0, …, n - 1`, as Mathlib's
`alternatingGroup (Fin n)`, with the product `στ` applying `τ` first. -/
abbrev AlternatingGroups (n : ℕ) : Type := alternatingGroup (Fin n)

end Catalogue
