import Catalogue.Support.FiniteClassicalGroups
import Catalogue.MinusTypeOrthogonalGroups

/-! O000736 (Minus-type orthogonal groups over finite fields). The group `O^-_{2n}(q)` consists of the
matrices `g ∈ GL_{2n}(𝔽_q)` with `Q^-(gx) = Q^-(x)` for the quadratic form
`Q^-(x) := x_1 y_1 + ⋯ + x_{n-1} y_{n-1} + z_1^2 + z_1 z_2 + a z_2^2`, where `X^2 + X + a` has no
root in `𝔽_q`. In Lean it is the isometry group of the form `MinusTypeOrthogonalGroups.form n K a`
of record O000512, on the coordinates indexed by `(Fin (n - 1) ⊕ Fin (n - 1)) ⊕ Fin 2`; for the
field `K = 𝔽_q` with `q` elements and such an `a` it is the record's group. -/

namespace Catalogue

/-- The orthogonal group `O^-_{2n}(K)` of the form
`x_1 y_1 + ⋯ + x_{n-1} y_{n-1} + z_1^2 + z_1 z_2 + a z_2^2` over the field `K`. -/
abbrev MinusTypeOrthogonalGroupsOverFiniteFields (n : ℕ) (K : Type) [Field K] (a : K) : Type :=
  ↥(FiniteClassicalGroups.isometryGroup (MinusTypeOrthogonalGroups.form n K a))

end Catalogue
