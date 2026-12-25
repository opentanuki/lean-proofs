import OpenTanuki.Algebra.NaiveBounds
import Catalogue.NullFiliformLeibnizAlgebras

/-! Over every field, the commutator of the null-filiform Leibniz algebra `NF_n` has tensor rank at
most the square of the dimension `n` of the algebra: expanding both factors in the basis writes the
map with one product for each pair of basis elements. -/

namespace NullFiliformLeibnizAlgebras.R007046

open OpenTanuki Catalogue Module

/-- Over every field, the commutator of the null-filiform Leibniz algebra `NF_n` has tensor rank at
most `n ^ 2`: one product for each pair of basis elements. -/
theorem main (n : ℕ) (F : Type*) [Field F] :
    bilinearRank (nullFiliformLeibnizCommutator n F) ≤ n ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (nullFiliformLeibnizCommutator n F)
  rw [finrank_eq_of_basis (NullFiliformLeibnizAlgebras.basis n F)] at h
  exact le_of_le_of_eq h (sq _).symm

end NullFiliformLeibnizAlgebras.R007046
