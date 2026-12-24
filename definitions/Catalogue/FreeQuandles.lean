import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.Group

/-! The free quandles: O000654 (Free quandles).

For the free group `F(X)` on `X = {x_1, …, x_k}`, Mathlib's `FreeGroup (Fin k)` with `x_{i+1}`
the generator `FreeGroup.of i`, the free quandle `FQ_k` is the set of the conjugates
`w⁻¹ x_i w` of the generators, with the operation `u ▷ v := v⁻¹ u v`. -/

namespace Catalogue

/-- The free quandle `FQ_k`: the conjugates `w⁻¹ x_i w` of the generators in the free group on
`k` generators. -/
def FreeQuandles (k : ℕ) : Type :=
  {u : FreeGroup (Fin k) // ∃ (i : Fin k) (w : FreeGroup (Fin k)), u = w⁻¹ * FreeGroup.of i * w}

namespace FreeQuandles

variable {k : ℕ}

/-- The conjugate `w⁻¹ x_i w` as an element of `FQ_k`. -/
def conj (i : Fin k) (w : FreeGroup (Fin k)) : FreeQuandles k := ⟨w⁻¹ * FreeGroup.of i * w, i, w, rfl⟩

/-- The element of `F(X)` underlying an element of `FQ_k`. -/
def val (u : FreeQuandles k) : FreeGroup (Fin k) := u.1

/-- The operation `u ▷ v := v⁻¹ u v`; a conjugate of a conjugate of `x_i` is a conjugate of
`x_i`. -/
instance : Mul (FreeQuandles k) :=
  ⟨fun u v => ⟨v.1⁻¹ * u.1 * v.1, by
    obtain ⟨i, w, hw⟩ := u.2
    exact ⟨i, w * v.1, by rw [hw, mul_inv_rev]; group⟩⟩⟩

/-- The operation is conjugation in the free group: `val (u ▷ v) = v⁻¹ u v`. -/
theorem val_mul (u v : FreeQuandles k) : val (u * v) = (val v)⁻¹ * val u * val v := rfl

instance : DecidableEq (FreeQuandles k) := inferInstanceAs (DecidableEq (Subtype _))

end FreeQuandles

end Catalogue
