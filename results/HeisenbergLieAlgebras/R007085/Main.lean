import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.HeisenbergLieAlgebras

/-! Over every field, the bracket of the Heisenberg Lie algebra `h_(2m+1)` has tensor rank at least
`2 m`. The center is spanned by `z`, and the brackets `[x_i, y_i] = z` and `[y_i, x_i] = -z` show
that the rows of the first flattening at `x_1, …, x_m, y_1, …, y_m` contain a diagonal submatrix
with entries `±1`. -/

namespace HeisenbergLieAlgebras.R007085

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the bracket of `h_(2m+1)` has tensor rank at least `2 m`: the brackets
`[x_i, y_i] = z` and `[y_i, x_i] = -z` make the brackets with the `2 m` noncentral basis elements
linearly independent. -/
theorem main (m : ℕ) (F : Type*) [Field F] : 2 * m ≤ bilinearRank (heisenbergLieBracket m F) := by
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

end HeisenbergLieAlgebras.R007085
