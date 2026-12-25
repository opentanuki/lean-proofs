import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.SparseMatrixVectorProduct

/-! Over every commutative ring with the strong rank condition, the product of a matrix supported on
`N` positions and a vector has tensor rank at most `N`: each entry `a_{ij}` meets only the
coordinate `v_j` of the vector. -/

namespace MatrixAlgebras.R010089

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the product of an `m × n` matrix
over `R` supported on the `N` positions `S` and a vector has tensor rank at most `N`. -/
theorem main (m n N : ℕ) (S : Fin N → Fin m × Fin n) (R : Type*) [CommRing R]
    [StrongRankCondition R] : bilinearRank (sparseMatrixVectorProduct R m n N S) ≤ N := by
  rw [sparseMatrixVectorProduct, bilinearRank_tensorBilin]
  refine (tensorRank_le_card_of_support _ (fun a => (a, (S a).2)) fun a b o h => ⟨a, ?_⟩).trans_eq
    (Fintype.card_fin N)
  simp only [sparseMatVecTensor, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h
  rw [h]

end MatrixAlgebras.R010089
