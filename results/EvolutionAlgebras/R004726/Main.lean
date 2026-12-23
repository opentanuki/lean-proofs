import OpenTanuki.Catalogue.Hessian
import OpenTanuki.Catalogue.Evolution

/-! Over every field of characteristic zero, the multiplication of the evolution algebra of the
adjacency matrix of the cycle C_4 has multiplicative complexity 4: a combination of its outputs has
Hessian rank 8, and 4 products suffice. -/

namespace EvolutionAlgebras.R004726

open OpenTanuki

/-- Over every field of characteristic zero, the evolution algebra of the adjacency matrix of the
cycle C_4 has multiplicative complexity 4. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    StraightLine.multiplicativeComplexity
      (Tensor.evolution F (Matrix.of ![![0, 1, 0, 1], ![1, 0, 1, 0], ![0, 1, 0, 1], ![1, 0, 1, 0]])).bilinearPolynomial = 4 := by
  have hl := Tensor.le_twice_multiplicativeComplexity_of_pairWitnesses F (Tensor.evolution ℤ (Matrix.of ![![0, 1, 0, 1], ![1, 0, 1, 0], ![0, 1, 0, 1], ![1, 0, 1, 0]])) _
      (Tensor.evolution_eq_cast F _) (μ := (![1, 1, 0, 0] : Fin 4 → ℤ)) (r := 8)
      (![0, 1, 2, 3, 4, 5, 6, 7] : Fin 8 → Fin 8) (![4, 5, 6, 7, 0, 1, 2, 3] : Fin 8 → Fin 8)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hu := Tensor.multiplicativeComplexity_evolution_le F (Matrix.of ![![0, 1, 0, 1], ![1, 0, 1, 0], ![0, 1, 0, 1], ![1, 0, 1, 0]])
  omega

end EvolutionAlgebras.R004726
