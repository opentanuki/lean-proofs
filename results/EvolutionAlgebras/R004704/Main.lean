import OpenTanuki.Catalogue.DiagonalMinor

/-! Over every field of characteristic zero, multiplication in the evolution algebra whose structure
matrix is rows `(0, 0)` and `(0, 1)` has border rank 1. Its first flattening has a diagonal minor as
large as a decomposition with one term for each nonzero square. -/

namespace EvolutionAlgebras.R004704

open OpenTanuki

/-- Over every field of characteristic zero, multiplication in the evolution algebra whose structure
matrix is rows `(0, 0)` and `(0, 1)` has border rank 1. -/
theorem main (F : Type) [Field F] [CharZero F] :
    borderRank (Tensor.evolutionTensor !![(0 : F), 0; 0, 1]) = 1 := by
  exact (Tensor.rank_evolution _ ![1] ![1] (by decide)
    (by
      intro i hi
      fin_cases i
      · funext o
        fin_cases o <;> simp
      · exact absurd rfl (hi 0))
    (by intro t; fin_cases t; simp)).2

end EvolutionAlgebras.R004704
