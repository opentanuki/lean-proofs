import OpenTanuki.Algebra.NaiveBounds
import Catalogue.ZassenhausAlgebras

/-! Over every field, the bracket of the Zassenhaus algebra `W(1; r)` of dimension `p^r` has tensor
rank at most the square of the dimension `p ^ r` of the algebra: expanding both factors in the basis
writes the map with one product for each pair of basis elements. -/

namespace ZassenhausAlgebras.R007057

open OpenTanuki Catalogue Module

/-- Over every field, the bracket of the Zassenhaus algebra `W(1; r)` of dimension `p^r` has tensor
rank at most `(p ^ r) ^ 2`: one product for each pair of basis elements. -/
theorem main (p r : ℕ) [Fact p.Prime] {K : Type*} [Field K] [DecidableEq K] (e : K ≃ Fin (p ^ r)) (F : Type*) [Field F] [Algebra K F] :
    bilinearRank (zassenhausBracket p r e F) ≤ (p ^ r) ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (zassenhausBracket p r e F)
  rw [finrank_eq_of_basis (ZassenhausAlgebras.basis p r e F)] at h
  exact le_of_le_of_eq h (sq _).symm

end ZassenhausAlgebras.R007057
