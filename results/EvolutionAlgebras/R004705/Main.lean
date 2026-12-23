import OpenTanuki.Catalogue.Evolution

/-! Over every field of characteristic zero, the multiplication of the evolution algebra of the
matrix with rows (0, 0) and (0, 1) has multiplicative complexity 1: its only nonzero output is a
multiple of the single product x_2 y_2. -/

namespace EvolutionAlgebras.R004705

open OpenTanuki

/-- Over every field of characteristic zero, the evolution algebra of the matrix with rows (0, 0)
and (0, 1) has multiplicative complexity 1. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    StraightLine.multiplicativeComplexity
      (Tensor.evolution F (Matrix.of ![![0, 0], ![0, 1]])).bilinearPolynomial = 1 :=
  le_antisymm
    ((StraightLine.multiplicativeComplexity_bilinearPolynomial_le _).trans
      (tensorRank_le (r := 1)
        ⟨fun _ => Pi.single 1 1, fun _ => Pi.single 1 1, fun _ k => ((Matrix.of ![![0, 0], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℤ) 1 k : F),
          by intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [Tensor.evolution]⟩))
    (Tensor.le_multiplicativeComplexity_of_intWitnesses F (Tensor.evolution ℤ _) _
      (Tensor.evolution_eq_cast F _) ![1] ![1] ![1] (by decide +kernel) (by decide +kernel))

end EvolutionAlgebras.R004705
