import OpenTanuki.Algebra.NaiveBounds
import Catalogue.NilpotentLieAlgebrasLieAlgdb

/-! Over every field, the bracket of a classified nilpotent Lie algebra of dimension `n` has tensor
rank at most the square of the dimension `n` of the algebra: expanding both factors in the basis
writes the map with one product for each pair of basis elements. -/

namespace NilpotentLieAlgebrasLieAlgdb.R007042

open OpenTanuki Catalogue Module

/-- Over every field, the bracket of a classified nilpotent Lie algebra of dimension `n` has tensor
rank at most `n ^ 2`: one product for each pair of basis elements. -/
theorem main (n : ℕ) (F : Type*) [Field F] (t : List (ℕ × ℕ × ℕ × F)) :
    bilinearRank (nilpotentLieAlgdbBracket n F t) ≤ n ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (nilpotentLieAlgdbBracket n F t)
  rw [finrank_eq_of_basis (NilpotentLieAlgebrasLieAlgdb.basis n F t)] at h
  exact le_of_le_of_eq h (sq _).symm

end NilpotentLieAlgebrasLieAlgdb.R007042
