import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.MatrixCommutator

/-! Over every field, the commutator `XY - YX` of `n × n` matrices has tensor rank at least
`n^2 - 1`. The kernel of `X ↦ [X, ·]` is the center of `M_n`, the scalar matrices, which span a
space of dimension at most one, so the first flattening has rank at least `n^2 - 1`. -/

namespace MatrixAlgebras.R010047

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the commutator of `n × n` matrices over `F` has tensor rank at least
`n ^ 2 - 1`. -/
theorem main (n : ℕ) (F : Type*) [Field F] :
    n ^ 2 - 1 ≤ bilinearRank (matrixCommutator n F) := by
  have h := finrank_sub_finrank_le_bilinearRank_sub_flip (LinearMap.mul F (MatrixAlgebras n F))
    (Submodule.span F {1}) fun x hx => by
      obtain ⟨c, rfl⟩ : x ∈ Set.range (Matrix.scalar (Fin n)) :=
        Matrix.mem_range_scalar_iff_commute_single'.mpr fun i j => (hx _).symm
      rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have h1 : finrank F (Submodule.span F ({1} : Set (MatrixAlgebras n F))) ≤ 1 :=
    (finrank_span_le_card ({1} : Set (MatrixAlgebras n F))).trans (by simp)
  rw [finrank_eq_of_basis (MatrixAlgebras.basis n F)] at h
  have e : bilinearRank (matrixCommutator n F) = bilinearRank
      (LinearMap.mul F (MatrixAlgebras n F) - (LinearMap.mul F (MatrixAlgebras n F)).flip) := rfl
  rw [e, sq]
  omega

end MatrixAlgebras.R010047
