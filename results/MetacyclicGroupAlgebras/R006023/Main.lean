import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.MetacyclicGroupAlgebras

/-! Over every nonzero commutative ring, the group commutator map `(e_g, e_h) ↦ e_(g⁻¹ h⁻¹ g h)` of
`R[G]`, for the metacyclic group `G` of order `m n`, has tensor rank at most `(m n)²`. One product
suffices for each of the `(m n)²` pairs of basis elements. -/

namespace MetacyclicGroupAlgebras.R006023

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, such as every nonzero
commutative ring, the group commutator map `(e_g, e_h) ↦ e_(g⁻¹ h⁻¹ g h)` of `R[G]` has tensor rank
at most `(m n)²`. -/
theorem main (m n r t : ℕ) [NeZero m] [NeZero n] [Fact ((r : ZMod m) ^ n = 1)] [Fact ((t : ZMod m) *
    r = t)] (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (metacyclicGroupAlgebraGroupCommutator m n r t R) ≤ (m * n) ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (metacyclicGroupAlgebraGroupCommutator m n r t R)
  rw [finrank_eq_of_basis (MetacyclicGroupAlgebras.basis m n r t R)] at h
  exact h.trans_eq (by ring)

end MetacyclicGroupAlgebras.R006023
