import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-! O000730 (Special linear groups over finite fields). The group `SL_n(q)` consists of the
`n × n` matrices of determinant `1` over `𝔽_q`. In Lean it is Mathlib's
`Matrix.SpecialLinearGroup (Fin n) K` over a field `K`, which is the record's group for the field
`K = 𝔽_q` with `q` elements. -/

namespace Catalogue

/-- The special linear group `SL_n(K)` of the `n × n` matrices of determinant `1` over the field
`K`. -/
abbrev SpecialLinearGroupsOverFiniteFields (n : ℕ) (K : Type) [Field K] : Type :=
  Matrix.SpecialLinearGroup (Fin n) K

end Catalogue
