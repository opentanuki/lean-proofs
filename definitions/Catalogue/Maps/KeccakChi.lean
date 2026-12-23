import Mathlib.Data.ZMod.Defs

/-! Keccak chi: M001399 (Keccak chi). -/

namespace Catalogue

/-- Keccak chi on one row of five bits, `b_i := a_i + (a_{i+1} + 1) a_{i+2}` with the indices
modulo `5`, as the function it computes over the field with two elements. -/
def keccakChi : (Fin 5 → ZMod 2) → (Fin 5 → ZMod 2) :=
  fun a i => a i + (a (i + 1) + 1) * a (i + 2)

end Catalogue
