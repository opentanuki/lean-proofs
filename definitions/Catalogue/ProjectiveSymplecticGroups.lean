import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.QuotientGroup.Defs

/-! O000504 (Projective symplectic groups). The projective symplectic group `C_n(q) = PSp_{2n}(q)`
is the symplectic group of the `2n × 2n` matrices `A` over `𝔽_q` with `A J Aᵀ = J`, for
`J := [[0, -I_n], [I_n, 0]]`, modulo its center. In Lean the symplectic group is Mathlib's
`Matrix.symplecticGroup (Fin n) K`, whose matrices are indexed by `Fin n ⊕ Fin n` and whose `J` is
`Matrix.J (Fin n) K`, with the blocks above. -/

namespace Catalogue

/-- The projective symplectic group `C_n(q) = PSp_{2n}(K) := Sp_{2n}(K)/Z(Sp_{2n}(K))` over a field
`K`, where `Sp_{2n}(K)` consists of the matrices `A` with `A J Aᵀ = J` for
`J = [[0, -I_n], [I_n, 0]]`; for the field `K = 𝔽_q` with `q` elements it is the group `C_n(q)`. -/
abbrev ProjectiveSymplecticGroups (n : ℕ) (K : Type*) [Field K] : Type _ :=
  Matrix.symplecticGroup (Fin n) K ⧸ Subgroup.center (Matrix.symplecticGroup (Fin n) K)

end Catalogue
