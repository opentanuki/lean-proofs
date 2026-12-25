import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.HeisenbergLieAlgebras

/-! Over every field, the bracket of the Heisenberg Lie algebra `h_(2m+1)` has tensor rank at most
`2 m`: the only pairs of basis elements with a nonzero bracket are `(x_i, y_i)` and `(y_i, x_i)`,
one for each of the first `2 m` basis indices. -/

namespace HeisenbergLieAlgebras.R007086

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the bracket of `h_(2m+1)` has tensor rank at most `2 m`, the number of
pairs of basis elements with a nonzero bracket. -/
theorem main (m : ℕ) (F : Type*) [Field F] : bilinearRank (heisenbergLieBracket m F) ≤ 2 * m := by
  let c : Fin (2 * m) → Fin (2 * m + 1) × Fin (2 * m + 1) := fun a =>
    (⟨a, by have := a.isLt; omega⟩, if h : (a : ℕ) < m then ⟨a + m, by omega⟩
      else ⟨a - m, by have := a.isLt; omega⟩)
  have hinj : Function.Injective c := fun a b hab =>
    Fin.ext (by simpa only [c, Prod.mk.injEq, Fin.mk.injEq] using (Prod.ext_iff.mp hab).1)
  have h := tensorRank_le_card_support_pairs (HeisenbergLieAlgebras.tensor m F)
    (Finset.univ.image c) (fun i j hij o => by
      have hi := i.isLt
      simp only [HeisenbergLieAlgebras.tensor]
      split_ifs with h1 h2
      · refine absurd (Finset.mem_image.mpr ⟨⟨i, by omega⟩, Finset.mem_univ _, ?_⟩) hij
        simp only [c, h1.2.1, ↓reduceDIte]
        exact Prod.ext rfl (Fin.ext (by simp only; omega))
      · have hm : ¬ (i : ℕ) < m := by omega
        refine absurd (Finset.mem_image.mpr ⟨⟨i, by omega⟩, Finset.mem_univ _, ?_⟩) hij
        simp only [c, hm, ↓reduceDIte]
        exact Prod.ext rfl (Fin.ext (by simp only; omega))
      · rfl)
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at h
  exact le_of_eq_of_le (algebraRank_structAlg _) h

end HeisenbergLieAlgebras.R007086
