import OpenTanuki.Catalogue.Evolution

/-! Over every field of characteristic zero, the multiplication of the evolution algebra of the
adjacency matrix of the path P_4 has multiplicative complexity 4: its 4 outputs are linearly
independent, and the 4 products x_i y_i suffice. -/

namespace EvolutionAlgebras.R004732

open OpenTanuki

/-- Over every field of characteristic zero, the evolution algebra of the adjacency matrix of the
path P_4 has multiplicative complexity 4. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    StraightLine.multiplicativeComplexity
      (Tensor.evolution F (Matrix.of ![![0, 1, 0, 0], ![1, 0, 1, 0], ![0, 1, 0, 1], ![0, 0, 1, 0]])).bilinearPolynomial = 4 :=
  le_antisymm (Tensor.multiplicativeComplexity_evolution_le F _)
    (Tensor.le_multiplicativeComplexity_of_linearIndependent _ id
      (Tensor.linearIndependent_of_intCertificate F (Tensor.evolution ℤ _) _
        (Tensor.evolution_eq_cast F _) id id id (Matrix.of ![![0, 1, 0, -1], ![1, 0, 0, 0], ![0, 0, 0, 1], ![-1, 0, 1, 0]]) 1 (by norm_num)
        (by decide +kernel)))

end EvolutionAlgebras.R004732
