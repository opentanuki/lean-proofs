import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.MatrixAlgebras

/-! Over every field, the multiplication of an `m × n` and an `n × p` matrix has tensor rank at
least `max(mn, np, mp)`. Each flattening of the tensor `⟨m, n, p⟩` has a private witness for every
index: the matrix unit `E_{ab}` of the first factor is detected by `E_{b1}` and the output entry
`(a, 1)`, the unit `E_{bc}` of the second factor by `E_{1b}` and the entry `(1, c)`, and the entry
`(a, c)` of the product is `E_{a1} E_{1c}`. -/

namespace MatrixAlgebras.R010045

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the multiplication of an `m × n` and an `n × p` matrix over `F`, for
positive `m`, `n`, and `p`, has tensor rank at least `max (m * n) (max (n * p) (m * p))`. -/
theorem main (m n p : ℕ) (hm : 0 < m) (hn : 0 < n) (hp : 0 < p) (F : Type*) [Field F] :
    max (m * n) (max (n * p) (m * p)) ≤ bilinearRank (matrixMultiplication F m n p) := by
  refine max_le ?_ (max_le ?_ ?_)
  · refine le_bilinearRank_tensorBilin_first _
      (fun x => (finProdFinEquiv ((finProdFinEquiv.symm x).2, ⟨0, hp⟩),
        finProdFinEquiv ((finProdFinEquiv.symm x).1, ⟨0, hp⟩))) (fun _ => 0) (fun x => ?_) ?_
    · obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective x
      simp
    · intro x x' hne hz
      obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective x
      obtain ⟨⟨a', b'⟩, rfl⟩ := finProdFinEquiv.surjective x'
      simp only [Equiv.symm_apply_apply, Tensor.matMul_apply] at hz
      split_ifs at hz with h
      · obtain ⟨rfl, rfl, -⟩ := h
        exact absurd rfl hne
      · exact absurd rfl hz
  · refine le_bilinearRank_tensorBilin_second _
      (fun y => (finProdFinEquiv (⟨0, hm⟩, (finProdFinEquiv.symm y).1),
        finProdFinEquiv (⟨0, hm⟩, (finProdFinEquiv.symm y).2))) (fun _ => 0) (fun y => ?_) ?_
    · obtain ⟨⟨b, c⟩, rfl⟩ := finProdFinEquiv.surjective y
      simp
    · intro y y' hne hz
      obtain ⟨⟨b, c⟩, rfl⟩ := finProdFinEquiv.surjective y
      obtain ⟨⟨b', c'⟩, rfl⟩ := finProdFinEquiv.surjective y'
      simp only [Equiv.symm_apply_apply, Tensor.matMul_apply] at hz
      split_ifs at hz with h
      · obtain ⟨-, rfl, rfl⟩ := h
        exact absurd rfl hne
      · exact absurd rfl hz
  · refine le_bilinearRank_tensorBilin_third _
      (fun z => (finProdFinEquiv ((finProdFinEquiv.symm z).1, ⟨0, hn⟩),
        finProdFinEquiv (⟨0, hn⟩, (finProdFinEquiv.symm z).2))) (fun _ => 0) (fun z => ?_) ?_
    · obtain ⟨⟨a, c⟩, rfl⟩ := finProdFinEquiv.surjective z
      simp
    · intro z z' hne hz
      obtain ⟨⟨a, c⟩, rfl⟩ := finProdFinEquiv.surjective z
      obtain ⟨⟨a', c'⟩, rfl⟩ := finProdFinEquiv.surjective z'
      simp only [Equiv.symm_apply_apply, Tensor.matMul_apply] at hz
      split_ifs at hz with h
      · obtain ⟨rfl, -, rfl⟩ := h
        exact absurd rfl hne
      · exact absurd rfl hz

end MatrixAlgebras.R010045
