import Mathlib.GroupTheory.Coxeter.Basic

/-! The Coxeter groups: O000880 (Coxeter groups).

For a Coxeter matrix `M`, in Mathlib's convention with `M i j = 0` for an infinite entry, the
Coxeter group `W_M` is Mathlib's `CoxeterMatrix.Group M`, the group with generators `s_i` and the
relations `(s_i s_j)^(M i j) = 1`. -/

namespace Catalogue

/-- The Coxeter group of a Coxeter matrix `M`, the group with generators `s_i` and the relations
`(s_i s_j)^(M i j) = 1`. -/
abbrev CoxeterGroups {B : Type*} (M : CoxeterMatrix B) : Type _ :=
  M.Group

end Catalogue
