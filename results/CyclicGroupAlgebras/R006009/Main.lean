import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.CyclicGroupAlgebras

/-! Over every nonzero commutative ring, multiplication in `R[C_n]`, for the cyclic group `C_n`, has
tensor rank at most `n²`. One product suffices for each of the `n²` pairs of basis elements. -/

namespace CyclicGroupAlgebras.R006009

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, such as every nonzero
commutative ring, multiplication in `R[C_n]` has tensor rank at most `n²`. -/
theorem main (n : ℕ) [NeZero n] (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (cyclicConvolution n R) ≤ n ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (cyclicConvolution n R)
  rw [finrank_eq_of_basis (CyclicGroupAlgebras.basis n R)] at h
  exact h.trans_eq (by ring)

end CyclicGroupAlgebras.R006009
