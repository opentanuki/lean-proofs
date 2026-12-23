import OpenTanuki.Catalogue.Evolution

/-! Over every field of characteristic zero, the multiplication of the evolution algebra of the
matrix with rows (0, 1) and (1, 1) has multiplicative complexity 2: its 2 outputs are linearly
independent, and the 2 products x_i y_i suffice. -/

namespace EvolutionAlgebras.R004711

open OpenTanuki

/-- Over every field of characteristic zero, the evolution algebra of the matrix with rows (0, 1)
and (1, 1) has multiplicative complexity 2. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    StraightLine.multiplicativeComplexity
      (Tensor.evolution F (Matrix.of ![![0, 1], ![1, 1]])).bilinearPolynomial = 2 :=
  le_antisymm (Tensor.multiplicativeComplexity_evolution_le F _)
    (Tensor.le_multiplicativeComplexity_of_linearIndependent _ id
      (Tensor.linearIndependent_of_intCertificate F (Tensor.evolution ℤ _) _
        (Tensor.evolution_eq_cast F _) id id id (Matrix.of ![![-1, 1], ![1, 0]]) 1 (by norm_num)
        (by decide +kernel)))

end EvolutionAlgebras.R004711
