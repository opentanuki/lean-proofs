import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

/-! O000502 (Projective special linear groups). The projective special linear group
`A_n(q) = PSL_{n+1}(q)` is the special linear group of the `(n + 1) × (n + 1)` matrices of
determinant `1` over the field `𝔽_q` with `q` elements, modulo its center. In Lean it is Mathlib's
`Matrix.ProjectiveSpecialLinearGroup` over a field `K`, which is the group of the record when `K` is
the field with `q` elements. -/

namespace Catalogue

/-- The projective special linear group `A_n(q) = PSL_{n+1}(K) := SL_{n+1}(K)/Z(SL_{n+1}(K))` of the
`(n + 1) × (n + 1)` matrices over a field `K`; for the field `K = 𝔽_q` with `q` elements it is the
group `A_n(q)`. -/
abbrev ProjectiveSpecialLinearGroups (n : ℕ) (K : Type*) [Field K] : Type _ :=
  Matrix.ProjectiveSpecialLinearGroup (Fin (n + 1)) K

end Catalogue
