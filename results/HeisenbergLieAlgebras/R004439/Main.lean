import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.HeisenbergLieAlgebras
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, the bracket of the Heisenberg Lie algebra `𝔥_{2m+1}` has tensor rank
`2m`. The only pairs of basis elements with a nonzero bracket are `(x_i, y_i)` and `(y_i, x_i)`,
which gives `2m` terms, and the rows of the first flattening at `x_1, …, x_m, y_1, …, y_m` contain
a triangular submatrix with entries `±1` on its diagonal. -/

namespace HeisenbergLieAlgebras.R004439
open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- The bracket of `𝔥_{2m+1}` has tensor rank at least `2m`. -/
theorem lower (m : ℕ) (F : Type*) [Field F] : 2 * m ≤ bilinearRank (heisenbergLieBracket m F) := by
  have h := le_tensorRank_of_triangular_first (HeisenbergLieAlgebras.tensor m F)
    (fun a : Fin (2 * m) => (⟨a, by have := a.isLt; omega⟩ : Fin (2 * m + 1)))
    (fun a => (if h : (a : ℕ) < m then ⟨a + m, by omega⟩
      else ⟨a - m, by have := a.isLt; omega⟩, ⟨2 * m, by omega⟩))
    (fun a b hab => by
      have ha := a.isLt
      have hb := b.isLt
      have hab' : (b : ℕ) < a := hab
      by_cases hbm : (b : ℕ) < m
      · simp only [hbm, ↓reduceDIte, HeisenbergLieAlgebras.tensor, true_and]
        split_ifs <;> first | rfl | omega
      · simp only [hbm, ↓reduceDIte, HeisenbergLieAlgebras.tensor, true_and]
        split_ifs <;> first | rfl | omega)
    (fun a => by
      have ha := a.isLt
      by_cases ham : (a : ℕ) < m
      · simp only [ham, ↓reduceDIte, ↓reduceIte, HeisenbergLieAlgebras.tensor, true_and]
        exact one_ne_zero
      · simp only [ham, ↓reduceDIte, ↓reduceIte, HeisenbergLieAlgebras.tensor, true_and, false_and]
        split_ifs with h
        · exact neg_ne_zero.mpr one_ne_zero
        · omega)
  exact h.trans_eq (algebraRank_structAlg (HeisenbergLieAlgebras.tensor m F)).symm

/-- The bracket of `𝔥_{2m+1}` has tensor rank at most `2m`. -/
theorem upper (m : ℕ) (F : Type*) [Field F] : bilinearRank (heisenbergLieBracket m F) ≤ 2 * m := by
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

theorem main (m : ℕ) :
    OpenTanuki.bilinearRank (Catalogue.heisenbergLieBracket m ℂ) = (2 * m) := by
  exact le_antisymm (upper m ℂ) (lower m ℂ)

end HeisenbergLieAlgebras.R004439