import OpenTanuki.Catalogue.Hessian
import OpenTanuki.Catalogue.Evolution

/-! Over every field of characteristic zero, the multiplication of the evolution algebra of the
matrix with e_1^2 = e_2^2 = e_3 and e_3^2 = 0 has multiplicative complexity 2: a combination of its
outputs has Hessian rank 4, and 2 products suffice. -/

namespace EvolutionAlgebras.R004723

open OpenTanuki

/-- Over every field of characteristic zero, the evolution algebra of the matrix with e_1^2 = e_2^2
= e_3 and e_3^2 = 0 has multiplicative complexity 2. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    StraightLine.multiplicativeComplexity
      (Tensor.evolution F (Matrix.of ![![0, 0, 1], ![0, 0, 1], ![0, 0, 0]])).bilinearPolynomial = 2 := by
  have hl := Tensor.le_twice_multiplicativeComplexity_of_pairWitnesses F (Tensor.evolution ℤ (Matrix.of ![![0, 0, 1], ![0, 0, 1], ![0, 0, 0]])) _
      (Tensor.evolution_eq_cast F _) (μ := (![0, 0, 1] : Fin 3 → ℤ)) (r := 4)
      (![0, 1, 3, 4] : Fin 4 → Fin 6) (![3, 4, 0, 1] : Fin 4 → Fin 6)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hu := (StraightLine.multiplicativeComplexity_bilinearPolynomial_le _).trans
    ((Tensor.tensorRank_le_card_support (Tensor.evolution ℤ (Matrix.of ![![0, 0, 1], ![0, 0, 1], ![0, 0, 0]])) (Tensor.evolution F _)
      (fun u v o h => by rw [Tensor.evolution_eq_cast, h, Int.cast_zero])).trans
      (show _ ≤ 2 by decide +kernel))
  omega

end EvolutionAlgebras.R004723
