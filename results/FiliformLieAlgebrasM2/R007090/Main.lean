import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.FiliformLieAlgebrasM2

/-! Over every field, the bracket of the filiform Lie algebra `m_2(n)` with `n ≥ 3` has tensor rank
at least `n - 1`, the dimension minus the dimension of the center. The brackets `[e_1, e_2] = e_3`
and `[e_i, e_1] = -e_(i+1)` for `2 ≤ i ≤ n - 1` give a diagonal submatrix of the first flattening
with entries `±1`. -/

namespace FiliformLieAlgebrasM2.R007090

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the bracket of `m_2(n)` with `n ≥ 3` has tensor rank at least `n - 1`: the
brackets with `e_1, …, e_(n-1)` are linearly independent. -/
theorem main (n : ℕ) (hn : 3 ≤ n) (F : Type*) [Field F] :
    n - 1 ≤ bilinearRank (filiformLieBracketM2 n F) := by
  have h := le_tensorRank_of_triangular_first (FiliformLieAlgebrasM2.tensor n F)
    (fun a : Fin (n - 1) => (⟨a, by omega⟩ : Fin n))
    (fun a => (⟨1 - a, by omega⟩, ⟨a + 1 + (1 - a), by have := a.isLt; omega⟩))
    (fun a b hab => by
      have ha := a.isLt
      have hb := b.isLt
      have hab' : (b : ℕ) < a := hab
      simp only [FiliformLieAlgebrasM2.tensor, FiliformLieAlgebrasM2.listed]
      split_ifs <;> first | omega | simp)
    (fun a => by
      have ha := a.isLt
      simp only [FiliformLieAlgebrasM2.tensor, FiliformLieAlgebrasM2.listed]
      split_ifs <;> first | omega | simp)
  exact h.trans_eq (algebraRank_structAlg (FiliformLieAlgebrasM2.tensor n F)).symm

end FiliformLieAlgebrasM2.R007090
