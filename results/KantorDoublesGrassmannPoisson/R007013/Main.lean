import OpenTanuki.Algebra.NaiveBounds
import Catalogue.KantorDoublesGrassmannPoisson

/-! Over every field, multiplication in the Kantor double `J(Γ_n)` of the Grassmann algebra on `n`
generators has tensor rank at most the square of the dimension `2^(n+1)` of the algebra: expanding
both factors in the basis writes the product with one multiplication for each pair of basis
elements. -/

namespace KantorDoublesGrassmannPoisson.R007013

open OpenTanuki Catalogue Module

/-- Over every field, multiplication in the Kantor double `J(Γ_n)` of the Grassmann algebra on `n`
generators has tensor rank at most `(2 ^ (n + 1)) ^ 2`: one product for each pair of basis elements.
-/
theorem main (n : ℕ) (F : Type*) [Field F] :
    bilinearRank (kantorDoubleGrassmannMultiplication n F) ≤ (2 ^ (n + 1)) ^ 2 := by
  have h := algebraRank_le_finrank_mul_finrank (R := F) (A := KantorDoublesGrassmannPoisson n F)
  rw [finrank_eq_of_basis (KantorDoublesGrassmannPoisson.basis n F)] at h
  exact le_of_le_of_eq h (sq _).symm

end KantorDoublesGrassmannPoisson.R007013
