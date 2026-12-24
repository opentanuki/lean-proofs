import Mathlib.LinearAlgebra.SymplecticGroup

/-! O000733 (Symplectic groups over finite fields). The group `Sp_{2n}(q)` consists of the
`2n × 2n` matrices `A` over `𝔽_q` with `A J Aᵀ = J` for `J := [[0, -I_n], [I_n, 0]]`. In Lean it is
Mathlib's `Matrix.symplecticGroup (Fin n) K` over a field `K`, defined by the same equation with the
same `J` (`Matrix.J`), with the rows and columns indexed by `Fin n ⊕ Fin n`; for the field `K = 𝔽_q`
with `q` elements it is the record's group. -/

namespace Catalogue

/-- The symplectic group `Sp_{2n}(K)` of the matrices `A` with `A J Aᵀ = J` over the field `K`. -/
abbrev SymplecticGroupsOverFiniteFields (n : ℕ) (K : Type) [Field K] : Type :=
  ↥(Matrix.symplecticGroup (Fin n) K)

end Catalogue
