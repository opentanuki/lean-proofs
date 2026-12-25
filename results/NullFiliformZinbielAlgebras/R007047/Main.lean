import OpenTanuki.Algebra.NaiveBounds
import Catalogue.NullFiliformZinbielAlgebras

/-! Over every field, the commutator of the null-filiform Zinbiel algebra `Z^d_1` has tensor rank at
most the square of the dimension `d` of the algebra: expanding both factors in the basis writes the
map with one product for each pair of basis elements. -/

namespace NullFiliformZinbielAlgebras.R007047

open OpenTanuki Catalogue Module

/-- Over every field, the commutator of the null-filiform Zinbiel algebra `Z^d_1` has tensor rank at
most `d ^ 2`: one product for each pair of basis elements. -/
theorem main (d : ℕ) (F : Type*) [Field F] :
    bilinearRank (nullFiliformZinbielCommutator d F) ≤ d ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (nullFiliformZinbielCommutator d F)
  rw [finrank_eq_of_basis (NullFiliformZinbielAlgebras.basis d F)] at h
  exact le_of_le_of_eq h (sq _).symm

end NullFiliformZinbielAlgebras.R007047
