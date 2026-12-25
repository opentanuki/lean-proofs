import OpenTanuki.Algebra.NaiveBounds
import Catalogue.SolomonTitsAlgebras

/-! Over every field `F`, the commutator `x y - y x` of the Solomon-Tits algebra `Σ_n` has tensor
rank at most `(n ^ n)²`. The basis is indexed by the elements of the monoid, and the ordered set
partitions of `{1, …, n}` are written as words of length `n` in the block indices `1, …, n`, so
there are at most `n^n` of them; one product for each pair of basis elements suffices. -/

namespace SolomonTitsAlgebras.R008127

open OpenTanuki Catalogue Module

/-- Over every field `F`, the commutator `x y - y x` of the Solomon-Tits algebra `Σ_n` has tensor
rank at most `(n ^ n)²`. -/
theorem main (n : ℕ) (F : Type*) [Field F] :
    bilinearRank (solomonTitsCommutator n F) ≤ (n ^ n) * (n ^ n) := by
  have h := bilinearRank_le_finrank_mul_finrank (solomonTitsCommutator n F)
  rw [finrank_eq_of_basis (Catalogue.SolomonTitsAlgebras.basis n F)] at h
  have hl : (SolomonTitsAlgebras.elems n).length ≤ n ^ n := by
    show ((words (pid n) n).filter _).length ≤ _
    exact (List.length_filter_le _ _).trans
      (by rw [length_words, pid, List.length_map, List.length_range])
  exact h.trans (Nat.mul_le_mul hl hl)

end SolomonTitsAlgebras.R008127
