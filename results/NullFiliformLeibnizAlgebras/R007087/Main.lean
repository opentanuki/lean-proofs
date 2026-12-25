import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.NullFiliformLeibnizAlgebras

/-! Over every field, the commutator `(x, y) ↦ x y - y x` of the null-filiform Leibniz algebra
`NF_n` with `n ≥ 3` has tensor rank at least `n - 1`. The commutators `[e_1, e_2] = -e_3` and `[e_i,
e_1] = e_(i+1)` for `2 ≤ i ≤ n - 1` make the commutators with `e_1, …, e_(n-1)` linearly
independent, through a diagonal submatrix of the first flattening, whose columns are written with
truncated subtraction so that `omega` checks the pattern. -/

namespace NullFiliformLeibnizAlgebras.R007087

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the commutator of `NF_n` with `n ≥ 3` has tensor rank at least `n - 1`:
the commutators with `e_1, …, e_(n-1)` are linearly independent. -/
theorem main (n : ℕ) (hn : 3 ≤ n) (F : Type*) [Field F] :
    n - 1 ≤ bilinearRank (nullFiliformLeibnizCommutator n F) := by
  have h := le_tensorRank_of_triangular_first
    (fun a b c => NullFiliformLeibnizAlgebras.tensor n F a b c -
      NullFiliformLeibnizAlgebras.tensor n F b a c)
    (fun a : Fin (n - 1) => (⟨a, by omega⟩ : Fin n))
    (fun a => (⟨1 - a, by omega⟩, ⟨a + 1 + (1 - a), by have := a.isLt; omega⟩))
    (fun a b hab => by
      have ha := a.isLt
      have hb := b.isLt
      have hab' : (b : ℕ) < a := hab
      simp only [NullFiliformLeibnizAlgebras.tensor]
      split_ifs <;> first | omega | simp)
    (fun a => by
      have ha := a.isLt
      simp only [NullFiliformLeibnizAlgebras.tensor]
      split_ifs <;> first | omega | simp)
  exact h.trans_eq (bilinearRank_structAlg_commutator (NullFiliformLeibnizAlgebras.tensor n F)).symm

end NullFiliformLeibnizAlgebras.R007087
