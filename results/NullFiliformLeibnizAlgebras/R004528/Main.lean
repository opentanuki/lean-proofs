import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Catalogue.DiagonalMinor
import Catalogue.NullFiliformLeibnizAlgebras
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, multiplication in the null-filiform Leibniz algebra `NF_n` with `n ≥ 2`
has tensor rank `n - 1`: the only nonzero products of basis vectors are `e_i e_1 = e_{i+1}`, which
give a decomposition, and a diagonal minor of the first flattening of the same size gives the
matching lower bound. -/

namespace NullFiliformLeibnizAlgebras.R004528
open OpenTanuki OpenTanuki.Phase1 Catalogue Module

theorem main (n : ℕ) (h_n : 2 ≤ n) :
    OpenTanuki.bilinearRank (Catalogue.nullFiliformLeibnizMultiplication n ℂ) = (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  refine (algebraRank_structAlg (NullFiliformLeibnizAlgebras.tensor (k + 1) ℂ)).trans ?_
  rw [NullFiliformLeibnizAlgebras.tensor_eq_nullFiliformLeibniz]
  exact (Tensor.rank_nullFiliformLeibniz k).1

end NullFiliformLeibnizAlgebras.R004528