import Catalogue.EvolutionAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Catalogue.Hessian
import OpenTanuki.Catalogue.Evolution
import Catalogue.RankHelpers.BilinearQuantities

namespace EvolutionAlgebras.R004738
open OpenTanuki Catalogue

/-- The multiplicative complexity of the evolution algebra in its natural basis. -/
theorem multiplicative_eq (F : Type) [Field F] [CharZero F] :
    StraightLine.multiplicativeComplexity
      (Tensor.evolution F (Matrix.of ![![0, 0, 1, 1, 1], ![0, 0, 1, 1, 1], ![1, 1, 0, 0, 0], ![1, 1, 0, 0, 0], ![1, 1, 0, 0, 0]])).bilinearPolynomial = 5 := by
  have hl := Tensor.le_twice_multiplicativeComplexity_of_pairWitnesses F (Tensor.evolution ℤ (Matrix.of ![![0, 0, 1, 1, 1], ![0, 0, 1, 1, 1], ![1, 1, 0, 0, 0], ![1, 1, 0, 0, 0], ![1, 1, 0, 0, 0]])) _
      (Tensor.evolution_eq_cast F _) (μ := (![1, 0, 1, 0, 0] : Fin 5 → ℤ)) (r := 10)
      (![0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : Fin 10 → Fin 10) (![5, 6, 7, 8, 9, 0, 1, 2, 3, 4] : Fin 10 → Fin 10)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hu := Tensor.multiplicativeComplexity_evolution_le F (Matrix.of ![![0, 0, 1, 1, 1], ![0, 0, 1, 1, 1], ![1, 1, 0, 0, 0], ![1, 1, 0, 0, 0], ![1, 1, 0, 0, 0]])
  omega

/-- The evolution algebra of the catalogue is the structure algebra of the integer evolution tensor. -/
theorem quadratic_bridge (F : Type) [Field F] :
    StraightLine.quadraticComplexity (bilinearPolynomials
      (evolutionAlgebraMultiplication 5 F (Matrix.of ![![0, 0, 1, 1, 1], ![0, 0, 1, 1, 1], ![1, 1, 0, 0, 0], ![1, 1, 0, 0, 0], ![1, 1, 0, 0, 0]]))) =
    StraightLine.quadraticComplexity
      (Tensor.evolution F ((Matrix.of ![![0, 0, 1, 1, 1], ![0, 0, 1, 1, 1], ![1, 1, 0, 0, 0], ![1, 1, 0, 0, 0], ![1, 1, 0, 0, 0]]) : Matrix (Fin 5) (Fin 5) ℤ)).bilinearPolynomial := by
  have ht : EvolutionAlgebras.tensor 5 F (Matrix.of ![![0, 0, 1, 1, 1], ![0, 0, 1, 1, 1], ![1, 1, 0, 0, 0], ![1, 1, 0, 0, 0], ![1, 1, 0, 0, 0]]) =
      Tensor.evolution F ((Matrix.of ![![0, 0, 1, 1, 1], ![0, 0, 1, 1, 1], ![1, 1, 0, 0, 0], ![1, 1, 0, 0, 0], ![1, 1, 0, 0, 0]]) : Matrix (Fin 5) (Fin 5) ℤ) := by
    funext a b c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [EvolutionAlgebras.tensor, Tensor.evolution]
  show StraightLine.quadraticComplexity (bilinearPolynomials
    (LinearMap.mul F (StructAlg F (EvolutionAlgebras.tensor 5 F (Matrix.of ![![0, 0, 1, 1, 1], ![0, 0, 1, 1, 1], ![1, 1, 0, 0, 0], ![1, 1, 0, 0, 0], ![1, 1, 0, 0, 0]]))))) = _
  rw [Phase1.quadraticComplexity_bilinearPolynomials_structAlg, ht]

theorem main (F : Type) [Field F] [CharZero F] :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.evolutionAlgebraMultiplication 5 F (Matrix.of ![![0, 0, 1, 1, 1], ![0, 0, 1, 1, 1], ![1, 1, 0, 0, 0], ![1, 1, 0, 0, 0], ![1, 1, 0, 0, 0]]))) = 5 := by
  rw [quadratic_bridge]
  apply le_antisymm
  · exact (Tensor.quadraticComplexity_le_tensorRank _).trans
      (tensorRank_le (Tensor.evolutionDecomposition F ((Matrix.of ![![0, 0, 1, 1, 1], ![0, 0, 1, 1, 1], ![1, 1, 0, 0, 0], ![1, 1, 0, 0, 0], ![1, 1, 0, 0, 0]]) : Matrix (Fin 5) (Fin 5) ℤ)))
  · exact (multiplicative_eq F).symm.le.trans
      (Tensor.multiplicativeComplexity_le_quadraticComplexity _)

end EvolutionAlgebras.R004738