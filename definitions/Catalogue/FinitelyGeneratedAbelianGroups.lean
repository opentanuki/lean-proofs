import OpenTanuki.GroupTheory.FGAbelian

/-! O000701 (Finitely generated abelian groups). The group `ℤ^r ⊕ ℤ/d_1 ⊕ ⋯ ⊕ ℤ/d_k` is the group of
tuples `(a, b)` with `a ∈ ℤ^r` and `b_i ∈ ℤ/d_i`, which add coordinatewise. In Lean it is the
framework's `OpenTanuki.GroupTheory.FGAb r d`, written multiplicatively as the group of a group
algebra is. The invariant-factor conditions `2 ≤ d_i` and `d_i ∣ d_{i+1}` of the record are
hypotheses of theorems, not part of the type. -/

namespace Catalogue

/-- The finitely generated abelian group `ℤ^r ⊕ ℤ/d_1 ⊕ ⋯ ⊕ ℤ/d_k`: the framework's `FGAb r d` of the
pairs `(a, b)` with `a : Fin r → ℤ` and `b i : ZMod (d i)`, written multiplicatively. -/
abbrev FinitelyGeneratedAbelianGroups {k : ℕ} (r : ℕ) (d : Fin k → ℕ) : Type :=
  Multiplicative (OpenTanuki.GroupTheory.FGAb r d)

end Catalogue
