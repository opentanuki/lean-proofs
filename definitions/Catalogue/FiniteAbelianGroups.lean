import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.TypeTags.Basic

/-! O000702 (Finite abelian groups). The finite abelian group `C_{d_1} × ⋯ × C_{d_k}` is the group
of index vectors `(a_1, …, a_k)` with `0 ≤ a_i < d_i`, which add coordinatewise, the `i`-th
coordinate modulo `d_i`. In Lean it is `(i : Fin k) → Fin (d i)` written multiplicatively, the group
of the finite abelian group algebras of record O000356. The invariant-factor conditions of the
record are hypotheses of theorems, not part of the type. -/

namespace Catalogue

/-- The finite abelian group `C_{d_1} × ⋯ × C_{d_k}`: the index vectors `a` with `a i : Fin (d i)`
under coordinatewise addition modulo `d_i`, written multiplicatively. -/
abbrev FiniteAbelianGroups (k : ℕ) (d : Fin k → ℕ) [∀ i, NeZero (d i)] : Type :=
  Multiplicative ((i : Fin k) → Fin (d i))

end Catalogue
