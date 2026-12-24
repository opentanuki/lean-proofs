import Mathlib.GroupTheory.FreeGroup.Reduce

/-! The free racks: O000652 (Free racks).

For the free group `F(X)` on `X = {x_1, …, x_k}`, Mathlib's `FreeGroup (Fin k)` with `x_{i+1}`
the generator `FreeGroup.of i`, the free rack `FR_k` is the set `X × F(X)` with the operation
`(a, w) ▷ (b, v) := (a, w v⁻¹ b v)`, where `b` is read as a generator of `F(X)`. -/

namespace Catalogue

/-- The free rack `FR_k`: the pairs `(a, w)` of a letter `a ∈ X` and a word `w ∈ F(X)`. -/
@[ext] structure FreeRacks (k : ℕ) where
  /-- The letter `a ∈ X`. -/
  a : Fin k
  /-- The element `w` of the free group `F(X)`. -/
  w : FreeGroup (Fin k)
  deriving DecidableEq

namespace FreeRacks

variable {k : ℕ}

/-- The operation `(a, w) ▷ (b, v) := (a, w v⁻¹ b v)`. -/
instance : Mul (FreeRacks k) := ⟨fun x y => ⟨x.a, x.w * y.w⁻¹ * FreeGroup.of y.a * y.w⟩⟩

/-- The operation of two pairs, by components. -/
theorem mul_def (x y : FreeRacks k) : x * y = ⟨x.a, x.w * y.w⁻¹ * FreeGroup.of y.a * y.w⟩ := rfl

end FreeRacks

end Catalogue
