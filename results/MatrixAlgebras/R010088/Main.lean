import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.SparseMatrixVectorProduct

/-! Over every field, the product of a matrix supported on `N` distinct positions and a vector has
tensor rank at least `N`. The entry at the position `(i, j)` is the coordinate `i` of the product
with the basis vector `e_j`, and no other entry contributes to it, so the first flattening is
injective. -/

namespace MatrixAlgebras.R010088

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the product of an `m × n` matrix over `F` supported on the `N` distinct
positions `S` and a vector has tensor rank at least `N`. -/
theorem main (m n N : ℕ) (S : Fin N → Fin m × Fin n) (hS : Function.Injective S) (F : Type*)
    [Field F] : N ≤ bilinearRank (sparseMatrixVectorProduct F m n N S) := by
  refine le_bilinearRank_tensorBilin_first _ (fun a => ((S a).2, (S a).1)) (fun _ => 0)
    (fun a => by simp [sparseMatVecTensor]) fun a a' hne hz => absurd ?_ hne
  simp only [sparseMatVecTensor, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hz
  exact hS (hz.trans (Prod.mk.eta))

end MatrixAlgebras.R010088
