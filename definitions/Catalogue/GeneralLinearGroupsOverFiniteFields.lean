import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! O000729 (General linear groups over finite fields). The group `GL_n(q)` consists of the
invertible `n × n` matrices over `𝔽_q`. In Lean it is Mathlib's `GL (Fin n) K` over a field `K`,
which is the record's group for the field `K = 𝔽_q` with `q` elements. -/

namespace Catalogue

/-- The general linear group `GL_n(K)` of the invertible `n × n` matrices over the field `K`. -/
abbrev GeneralLinearGroupsOverFiniteFields (n : ℕ) (K : Type) [Field K] : Type := GL (Fin n) K

end Catalogue
