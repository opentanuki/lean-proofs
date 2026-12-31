import Catalogue.FiliformLieAlgebrasM1
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.DiagonalMinor
import Mathlib.Basic.Complex.Basic

/-! The bracket of the filiform Lie algebra `𝔪_1(2k)` has border rank at least `2k - 1` over
`ℂ`: the brackets `[e_1, e_2] = e_3` and `[e_i, e_1] = -e_{i+1}` for `2 ≤ i ≤ 2k - 1` give a
diagonal minor of size `2k - 1` in the first flattening. -/

namespace FiliformLieAlgebrasM1.R004497
open OpenTanuki Catalogue

theorem main (k : ℕ) (h_k : 3 ≤ k) :
    (2 * k - 1) ≤ OpenTanuki.bilinearBorderRank (Catalogue.filiformLieBracketM1 k ℂ) := by
  refine le_of_le_of_eq ?_ (OpenTanuki.Phase1.bilinearBorderRank_structAlg _).symm
  refine le_borderRank_of_diagonal_first _ (r := 2 * k - 1) (fun t => ⟨t, by omega⟩)
    (fun t => if (t : ℕ) = 0 then (⟨1, by omega⟩, ⟨2, by omega⟩) else (⟨0, by omega⟩, ⟨t + 1, by omega⟩))
    (fun t => if (t : ℕ) = 0 then 1 else -1) (fun t => ?_) (fun t t' => ?_)
  · split_ifs
    · exact one_ne_zero
    · exact neg_ne_zero.mpr one_ne_zero
  · have ht := t.isLt
    have ht' := t'.isLt
    by_cases h0 : (t' : ℕ) = 0
    · simp only [h0, ↓reduceIte, FiliformLieAlgebrasM1.tensor, FiliformLieAlgebrasM1.listed,
        Fin.ext_iff, and_true]
      split_ifs <;> first | (exfalso; omega) | norm_num
    · simp only [h0, ↓reduceIte, FiliformLieAlgebrasM1.tensor, FiliformLieAlgebrasM1.listed,
        Fin.ext_iff, true_and]
      split_ifs <;> first | (exfalso; omega) | norm_num

end FiliformLieAlgebrasM1.R004497