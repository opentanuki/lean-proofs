import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.GroupAlgebras

/-! Over every nonzero commutative ring, multiplication in `R[D_N]`, for the dihedral group `D_N` of
order `2 N`, has tensor rank at most `4 N²`. One product suffices for each of the `4 N²` pairs of
basis elements. -/

namespace GroupAlgebras.R006063

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, such as every nonzero
commutative ring, multiplication in `R[D_N]` has tensor rank at most `4 N²`. -/
theorem main (N : ℕ) [NeZero N] (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (dihedralGroupAlgebraMultiplication N R) ≤ 4 * N ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (dihedralGroupAlgebraMultiplication N R)
  rw [finrank_eq_of_basis (DihedralGroupAlgebras.basis N R)] at h
  exact h.trans_eq (by ring)

end GroupAlgebras.R006063
