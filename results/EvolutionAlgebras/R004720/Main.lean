import OpenTanuki.Catalogue.Hessian
import OpenTanuki.Catalogue.Evolution

/-! Over every field of characteristic zero, the multiplication of the evolution algebra of the
adjacency matrix of the path P_3 has multiplicative complexity 3: a combination of its outputs has
Hessian rank 6, and 3 products suffice. -/

namespace EvolutionAlgebras.R004720

open OpenTanuki

/-- Over every field of characteristic zero, the evolution algebra of the adjacency matrix of the
path P_3 has multiplicative complexity 3. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    StraightLine.multiplicativeComplexity
      (Tensor.evolution F (Matrix.of ![![0, 1, 0], ![1, 0, 1], ![0, 1, 0]])).bilinearPolynomial = 3 := by
  have hl := Tensor.le_twice_multiplicativeComplexity_of_pairWitnesses F (Tensor.evolution ℤ (Matrix.of ![![0, 1, 0], ![1, 0, 1], ![0, 1, 0]])) _
      (Tensor.evolution_eq_cast F _) (μ := (![1, 1, 0] : Fin 3 → ℤ)) (r := 6)
      (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 6) (![3, 4, 5, 0, 1, 2] : Fin 6 → Fin 6)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hu := Tensor.multiplicativeComplexity_evolution_le F (Matrix.of ![![0, 1, 0], ![1, 0, 1], ![0, 1, 0]])
  omega

end EvolutionAlgebras.R004720
