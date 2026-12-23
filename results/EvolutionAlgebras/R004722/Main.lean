import OpenTanuki.Catalogue.DiagonalMinor

/-! Over every field of characteristic zero, multiplication in the evolution algebra whose structure
matrix is `e₁² = e₂² = e₃` and `e₃² = 0` has border rank 2. Its first flattening has a diagonal
minor as large as a decomposition with one term for each nonzero square. -/

namespace EvolutionAlgebras.R004722

open OpenTanuki

/-- Over every field of characteristic zero, multiplication in the evolution algebra whose structure
matrix is `e₁² = e₂² = e₃` and `e₃² = 0` has border rank 2. -/
theorem main (F : Type) [Field F] [CharZero F] :
    borderRank (Tensor.evolutionTensor !![(0 : F), 0, 1; 0, 0, 1; 0, 0, 0]) = 2 := by
  exact (Tensor.rank_evolution _ ![0, 1] ![2, 2] (by decide)
    (by
      intro i hi
      fin_cases i
      · exact absurd rfl (hi 0)
      · exact absurd rfl (hi 1)
      · funext o
        fin_cases o <;> simp)
    (by intro t; fin_cases t <;> simp)).2

end EvolutionAlgebras.R004722
