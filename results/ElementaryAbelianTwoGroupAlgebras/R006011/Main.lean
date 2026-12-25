import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.ElementaryAbelian2GroupAlgebras

/-! Over every nonzero commutative ring, multiplication in `R[C_2^n]`, for the elementary abelian
group `C_2^n`, has tensor rank at most `4^n`. One product suffices for each of the `4^n` pairs of
basis elements. -/

namespace ElementaryAbelianTwoGroupAlgebras.R006011

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, such as every nonzero
commutative ring, multiplication in `R[C_2^n]` has tensor rank at most `4^n`. -/
theorem main (n : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (dyadicConvolution n R) ≤ 4 ^ n := by
  have h := bilinearRank_le_finrank_mul_finrank (dyadicConvolution n R)
  rw [finrank_eq_of_basis (ElementaryAbelian2GroupAlgebras.basis n R)] at h
  exact h.trans_eq (by rw [← mul_pow]; norm_num)

end ElementaryAbelianTwoGroupAlgebras.R006011
