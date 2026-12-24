import Catalogue.Support.FiniteClassicalGroups
import Catalogue.OddDimensionalOrthogonalGroups

/-! O000734 (Odd-dimensional orthogonal groups over finite fields). For odd `q`, the group
`O_{2n+1}(q)` consists of the matrices `g ∈ GL_{2n+1}(𝔽_q)` with `Q(gx) = Q(x)` for the quadratic
form `Q(x) := x_0^2 + x_1 y_1 + ⋯ + x_n y_n`. In Lean it is the isometry group of the form
`OddDimensionalOrthogonalGroups.form n K` of record O000503, on the coordinates indexed by
`Unit ⊕ (Fin n ⊕ Fin n)`; for the field `K = 𝔽_q` with an odd number `q` of elements it is the
record's group. -/

namespace Catalogue

/-- The orthogonal group `O_{2n+1}(K)` of the form `x_0^2 + x_1 y_1 + ⋯ + x_n y_n` over the field
`K`. -/
abbrev OddDimensionalOrthogonalGroupsOverFiniteFields (n : ℕ) (K : Type) [Field K] : Type :=
  ↥(FiniteClassicalGroups.isometryGroup (OddDimensionalOrthogonalGroups.form n K))

end Catalogue
