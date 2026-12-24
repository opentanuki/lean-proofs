import Catalogue.AlternatingGroups

/-! Checks of the definition of O000501 (Alternating groups) for `n = 3` and `n = 4`, with values
computed by hand from the record's text: a transposition is odd, a three-cycle is even, and
`A_4` has `4!/2 = 12` elements. -/

namespace Catalogue.Tests.AlternatingGroups

open Catalogue

/-- The transposition of the points `0` and `1` is not in `A_3`. -/
example : Equiv.swap (0 : Fin 3) 1 ∉ alternatingGroup (Fin 3) := fun h =>
  absurd (Equiv.Perm.mem_alternatingGroup.mp h) (by decide)

/-- The three-cycle `0 ↦ 1 ↦ 2 ↦ 0`, a product of two transpositions, is in `A_3`. -/
example : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ∈ alternatingGroup (Fin 3) :=
  Equiv.Perm.mem_alternatingGroup.mpr (by decide)

/-- The group `A_4` has twelve elements. -/
example : Fintype.card (AlternatingGroups 4) = 12 := by decide

end Catalogue.Tests.AlternatingGroups
