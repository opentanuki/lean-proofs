import Catalogue.Support.FiniteClassicalGroups
import Catalogue.PlusTypeOrthogonalGroups

/-! O000735 (Plus-type orthogonal groups over finite fields). The group `O^+_{2n}(q)` consists of the
matrices `g ∈ GL_{2n}(𝔽_q)` with `Q^+(gx) = Q^+(x)` for the quadratic form
`Q^+(x) := x_1 y_1 + ⋯ + x_n y_n`. In Lean it is the isometry group of the form
`PlusTypeOrthogonalGroups.form n K` of record O000505, on the coordinates indexed by `Fin n ⊕ Fin n`;
for the field `K = 𝔽_q` with `q` elements it is the record's group. -/

namespace Catalogue

/-- The orthogonal group `O^+_{2n}(K)` of the form `x_1 y_1 + ⋯ + x_n y_n` over the field `K`. -/
abbrev PlusTypeOrthogonalGroupsOverFiniteFields (n : ℕ) (K : Type) [Field K] : Type :=
  ↥(FiniteClassicalGroups.isometryGroup (PlusTypeOrthogonalGroups.form n K))

end Catalogue
