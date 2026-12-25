import OpenTanuki.Algebra.NaiveBounds
import Catalogue.OneParametricFiliformLeibnizAlgebras

/-! Over every field, multiplication in the filiform Leibniz algebra `F_n(θ)` has tensor rank at
most the square of the dimension `n` of the algebra: expanding both factors in the basis writes the
map with one product for each pair of basis elements. -/

namespace OneParametricFiliformLeibnizAlgebras.R007035

open OpenTanuki Catalogue Module

/-- Over every field, multiplication in the filiform Leibniz algebra `F_n(θ)` has tensor rank at
most `n ^ 2`: one product for each pair of basis elements. -/
theorem main (n : ℕ) (F : Type*) [Field F] (θ : F) :
    bilinearRank (filiformLeibnizMultiplication n F θ) ≤ n ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (filiformLeibnizMultiplication n F θ)
  rw [finrank_eq_of_basis (OneParametricFiliformLeibnizAlgebras.basis n F θ)] at h
  exact le_of_le_of_eq h (sq _).symm

end OneParametricFiliformLeibnizAlgebras.R007035
