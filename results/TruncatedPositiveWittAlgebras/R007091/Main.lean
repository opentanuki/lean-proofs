import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.TruncatedPositiveWittAlgebras

/-! Over every field of characteristic zero, the bracket of the truncated positive Witt algebra
`V_n` with `n ≥ 3` has tensor rank at least `n - 1`. The brackets `[e_1, e_2] = e_3` and `[e_i, e_1]
= (1 - i) e_(i+1)` for `2 ≤ i ≤ n - 1` give a diagonal submatrix of the first flattening, whose
entries are nonzero in characteristic zero. -/

namespace TruncatedPositiveWittAlgebras.R007091

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F` of characteristic zero, the bracket of `V_n` with `n ≥ 3` has tensor rank
at least `n - 1`: the brackets with `e_1, …, e_(n-1)` are linearly independent. -/
theorem main (n : ℕ) (hn : 3 ≤ n) (F : Type*) [Field F] [CharZero F] :
    n - 1 ≤ bilinearRank (truncatedPositiveWittBracket n F) := by
  have h := le_tensorRank_of_triangular_first (TruncatedPositiveWittAlgebras.tensor n F)
    (fun a : Fin (n - 1) => (⟨a, by omega⟩ : Fin n))
    (fun a => (⟨1 - a, by omega⟩, ⟨a + 1 + (1 - a), by have := a.isLt; omega⟩))
    (fun a b hab => by
      have ha := a.isLt
      have hb := b.isLt
      have hab' : (b : ℕ) < a := hab
      simp only [TruncatedPositiveWittAlgebras.tensor]
      split_ifs <;> first | omega | simp)
    (fun a => by
      have ha := a.isLt
      simp only [TruncatedPositiveWittAlgebras.tensor]
      split_ifs with h
      · exact sub_ne_zero.mpr fun h' => absurd (Nat.cast_injective h') (by omega)
      · omega)
  exact h.trans_eq (algebraRank_structAlg (TruncatedPositiveWittAlgebras.tensor n F)).symm

end TruncatedPositiveWittAlgebras.R007091
