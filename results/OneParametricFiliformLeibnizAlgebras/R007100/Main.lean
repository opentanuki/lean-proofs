import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.OneParametricFiliformLeibnizAlgebras

/-! Over every field and for every `θ`, the commutator `(x, y) ↦ x y - y x` of the filiform Leibniz
algebra `F_n(θ)` with `n ≥ 4` has tensor rank at least `n - 1`. The commutators `[e_1, e_3] = -e_4`
and `[e_i, e_1] = e_(i+1)` for `2 ≤ i ≤ n - 1` give a diagonal submatrix of the first flattening
with entries `±1`; the columns are written with truncated subtraction so that `omega` checks the
pattern. -/

namespace OneParametricFiliformLeibnizAlgebras.R007100

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F` and for every `θ ∈ F`, the commutator of `F_n(θ)` with `n ≥ 4` has tensor
rank at least `n - 1`: the commutators with `e_1, …, e_(n-1)` are linearly independent. -/
theorem main (n : ℕ) (hn : 4 ≤ n) (F : Type*) [Field F] (θ : F) :
    n - 1 ≤ bilinearRank (filiformLeibnizCommutator n F θ) := by
  have h := le_tensorRank_of_triangular_first
    (fun a b c => OneParametricFiliformLeibnizAlgebras.tensor n θ a b c -
      OneParametricFiliformLeibnizAlgebras.tensor n θ b a c)
    (fun a : Fin (n - 1) => (⟨a, by omega⟩ : Fin n))
    (fun a => (⟨2 * (1 - a), by omega⟩, ⟨a + 1 + 2 * (1 - a), by have := a.isLt; omega⟩))
    (fun a b hab => by
      have ha := a.isLt
      have hb := b.isLt
      have hab' : (b : ℕ) < a := hab
      simp only [OneParametricFiliformLeibnizAlgebras.tensor]
      split_ifs <;> first | omega | simp)
    (fun a => by
      have ha := a.isLt
      simp only [OneParametricFiliformLeibnizAlgebras.tensor]
      split_ifs <;> first | omega | simp)
  exact h.trans_eq
    (bilinearRank_structAlg_commutator (OneParametricFiliformLeibnizAlgebras.tensor n θ)).symm

end OneParametricFiliformLeibnizAlgebras.R007100
