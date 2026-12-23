import OpenTanuki.Catalogue.DiagonalMinor

/-! Over every field of characteristic zero, multiplication in the evolution algebra whose structure
matrix is the adjacency matrix of the star `K₁,₄` has tensor rank 5. Its first flattening has a
diagonal minor as large as a decomposition with one term for each nonzero square. -/

namespace EvolutionAlgebras.R004733

open OpenTanuki

/-- Over every field of characteristic zero, multiplication in the evolution algebra whose structure
matrix is the adjacency matrix of the star `K₁,₄` has tensor rank 5. -/
theorem main (F : Type) [Field F] [CharZero F] :
    tensorRank (Tensor.evolutionTensor !![(0 : F), 1, 1, 1, 1; 1, 0, 0, 0, 0; 1, 0, 0, 0, 0; 1, 0, 0, 0, 0; 1, 0, 0, 0, 0]) = 5 := by
  exact (Tensor.rank_evolution _ id ![1, 0, 0, 0, 0] Function.injective_id
    (fun i hi => absurd rfl (hi i))
    (by intro t; fin_cases t <;> simp)).1

end EvolutionAlgebras.R004733
