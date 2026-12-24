import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.QuotientGroup.Defs

/-! O000732 (Projective general linear groups). The group `PGL_n(q)` is the quotient of
`GL_n(q)` by its center, the group of the nonzero scalar matrices. In Lean it is the quotient of
Mathlib's `GL (Fin n) K` by `Subgroup.center`, which is the record's group for the field `K = 𝔽_q`
with `q` elements. -/

namespace Catalogue

/-- The projective general linear group `PGL_n(K) := GL_n(K)/Z(GL_n(K))` over the field `K`. -/
abbrev ProjectiveGeneralLinearGroups (n : ℕ) (K : Type) [Field K] : Type :=
  GL (Fin n) K ⧸ Subgroup.center (GL (Fin n) K)

end Catalogue
