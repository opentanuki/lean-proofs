import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.AlternatingGroupAlgebras

/-! Over every nonzero commutative ring, the group commutator map `(e_g, e_h) ↦ e_(g⁻¹ h⁻¹ g h)` of
`R[A_n]`, for the alternating group `A_n` on `n ≥ 2` letters, has tensor rank at most `(n!/2)²`. One
product suffices for each of the `(n!/2)²` pairs of basis elements. -/

namespace AlternatingGroupAlgebras.R006005

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, such as every nonzero
commutative ring, the group commutator map `(e_g, e_h) ↦ e_(g⁻¹ h⁻¹ g h)` of `R[A_n]`, for `n ≥ 2`,
has tensor rank at most `(n!/2)²`. -/
theorem main (n : ℕ) (hn : 2 ≤ n) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (alternatingGroupAlgebraGroupCommutator n R) ≤ (n.factorial / 2) ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (alternatingGroupAlgebraGroupCommutator n R)
  rw [finrank_eq_of_basis (AlternatingGroupAlgebras.basis n hn R)] at h
  exact h.trans_eq (by ring)

end AlternatingGroupAlgebras.R006005
