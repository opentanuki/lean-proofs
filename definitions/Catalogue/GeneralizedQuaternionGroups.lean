import Catalogue.DicyclicGroups

/-! O000708 (Generalized quaternion groups). The generalized quaternion group `Q_{2^n}` of order
`2^n`, for `n ≥ 3`, is the dicyclic group `Dic_{2^{n-2}}`, so in Lean it is
`DicyclicGroups (2^(n-2))`, Mathlib's `QuaternionGroup (2^(n-2))`. -/

namespace Catalogue

/-- The generalized quaternion group `Q_{2^n}` of order `2^n` for `n ≥ 3`: the dicyclic group
`Dic_{2^{n-2}}`. -/
abbrev GeneralizedQuaternionGroups (n : ℕ) : Type := DicyclicGroups (2 ^ (n - 2))

end Catalogue
