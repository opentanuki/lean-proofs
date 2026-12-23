import OpenTanuki.Catalogue.Hessian
import OpenTanuki.Catalogue.Evolution

/-! Over every field of characteristic zero, the multiplication of the evolution algebra of the
adjacency matrix of K_{2,3} with parts {e_1, e_2} and {e_3, e_4, e_5} has multiplicative complexity
5: a combination of its outputs has Hessian rank 10, and 5 products suffice. -/

namespace EvolutionAlgebras.R004738

open OpenTanuki

/-- Over every field of characteristic zero, the evolution algebra of the adjacency matrix of
K_{2,3} with parts {e_1, e_2} and {e_3, e_4, e_5} has multiplicative complexity 5. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    StraightLine.multiplicativeComplexity
      (Tensor.evolution F (Matrix.of ![![0, 0, 1, 1, 1], ![0, 0, 1, 1, 1], ![1, 1, 0, 0, 0], ![1, 1, 0, 0, 0], ![1, 1, 0, 0, 0]])).bilinearPolynomial = 5 := by
  have hl := Tensor.le_twice_multiplicativeComplexity_of_pairWitnesses F (Tensor.evolution ℤ (Matrix.of ![![0, 0, 1, 1, 1], ![0, 0, 1, 1, 1], ![1, 1, 0, 0, 0], ![1, 1, 0, 0, 0], ![1, 1, 0, 0, 0]])) _
      (Tensor.evolution_eq_cast F _) (μ := (![1, 0, 1, 0, 0] : Fin 5 → ℤ)) (r := 10)
      (![0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : Fin 10 → Fin 10) (![5, 6, 7, 8, 9, 0, 1, 2, 3, 4] : Fin 10 → Fin 10)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hu := Tensor.multiplicativeComplexity_evolution_le F (Matrix.of ![![0, 0, 1, 1, 1], ![0, 0, 1, 1, 1], ![1, 1, 0, 0, 0], ![1, 1, 0, 0, 0], ![1, 1, 0, 0, 0]])
  omega

end EvolutionAlgebras.R004738
