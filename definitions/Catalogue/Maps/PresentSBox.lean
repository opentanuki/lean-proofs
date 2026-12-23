import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.BigOperators.Fin

/-! The PRESENT S-box: M001398 (PRESENT S-box). -/

namespace Catalogue

/-- The values `S(0), …, S(15)` of the PRESENT S-box,
`C, 5, 6, B, 9, 0, A, D, 3, E, F, 8, 4, 7, 1, 2` in hexadecimal. -/
def presentSBoxTable : List ℕ :=
  [0xC, 0x5, 0x6, 0xB, 0x9, 0x0, 0xA, 0xD, 0x3, 0xE, 0xF, 0x8, 0x4, 0x7, 0x1, 0x2]

/-- The PRESENT S-box on the bits `x_0, x_1, x_2, x_3` of a nibble, from the least significant:
output bit `j` is bit `j` of `S(x_0 + 2x_1 + 4x_2 + 8x_3)`, as the function it computes over the
field with two elements. -/
def presentSBox : (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) :=
  fun x j => if (presentSBoxTable.getD (∑ i : Fin 4, (x i).val * 2 ^ (i : ℕ)) 0).testBit j then 1
    else 0

end Catalogue
