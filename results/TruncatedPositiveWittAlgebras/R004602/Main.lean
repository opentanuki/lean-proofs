import Catalogue.TruncatedPositiveWittAlgebras
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.DiagonalMinor
import Mathlib.Basic.Complex.Basic

/-! The bracket of the truncated positive Witt algebra `V_n`, `n ≥ 3`, has border rank at least
`n - 1` over `ℂ`: the brackets `[e_1, e_2] = e_3` and `[e_i, e_1] = (1 - i) e_{i+1}` for
`2 ≤ i ≤ n - 1` give a diagonal minor of size `n - 1` in the first flattening. -/

namespace TruncatedPositiveWittAlgebras.R004602
open OpenTanuki Catalogue

theorem main (n : ℕ) (h_n : 6 ≤ n) :
    (n - 1) ≤ OpenTanuki.bilinearBorderRank (Catalogue.truncatedPositiveWittBracket n ℂ) := by
  refine le_of_le_of_eq ?_ (OpenTanuki.Phase1.bilinearBorderRank_structAlg _).symm
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [show k + 3 - 1 = k + 2 by omega]
  refine le_borderRank_of_diagonal_first _ (fun t => ⟨t, by omega⟩)
    (fun t => if (t : ℕ) = 0 then (⟨1, by omega⟩, ⟨2, by omega⟩) else (⟨0, by omega⟩, ⟨t + 1, by omega⟩))
    (fun t => if (t : ℕ) = 0 then 1 else -((t : ℕ) : ℂ)) (fun t => ?_) (fun t t' => ?_)
  · split_ifs with h
    · exact one_ne_zero
    · exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr h)
  · have ht := t.isLt
    have ht' := t'.isLt
    by_cases h0 : (t' : ℕ) = 0
    · simp only [h0, ↓reduceIte, TruncatedPositiveWittAlgebras.tensor, Fin.ext_iff]
      split_ifs with h1 h2 h3 <;> try first | rfl | (exfalso; omega)
      rw [show (t : ℕ) = 0 by omega]
      norm_num
    · simp only [h0, ↓reduceIte, TruncatedPositiveWittAlgebras.tensor, Fin.ext_iff]
      split_ifs with h1 h2 <;> try first | rfl | (exfalso; omega)
      push_cast
      ring

end TruncatedPositiveWittAlgebras.R004602