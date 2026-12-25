import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Catalogue.DiagonalMinor
import Catalogue.NullFiliformLeibnizAlgebras

/-! Over every field, multiplication in the null-filiform Leibniz algebra `NF_n` of dimension `n ≥
1` has tensor rank exactly `n - 1`. Its structure constants are the library tensor
`Tensor.nullFiliformLeibniz`, whose only nonzero products of basis vectors are `e_i e_1 = e_(i+1)`;
these `n - 1` products give a decomposition, and a diagonal minor of the first flattening of the
same size gives the matching lower bound (`Tensor.rank_nullFiliformLeibniz`). -/

namespace NullFiliformLeibnizAlgebras.R007084

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, multiplication in `NF_n` with `n ≥ 1` has tensor rank `n - 1`, the number
of nonzero products `e_i e_1 = e_(i+1)` of basis vectors. -/
theorem main (n : ℕ) (hn : 0 < n) (F : Type*) [Field F] :
    bilinearRank (nullFiliformLeibnizMultiplication n F) = n - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  refine (algebraRank_structAlg (NullFiliformLeibnizAlgebras.tensor (k + 1) F)).trans ?_
  rw [NullFiliformLeibnizAlgebras.tensor_eq_nullFiliformLeibniz]
  exact (Tensor.rank_nullFiliformLeibniz k).1

end NullFiliformLeibnizAlgebras.R007084
