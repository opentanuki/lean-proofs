import Catalogue.EvolutionAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Catalogue.Evolution
import OpenTanuki.Catalogue.Hessian
import Catalogue.RankHelpers.BilinearQuantities

namespace EvolutionAlgebras.R004711
open OpenTanuki Catalogue

/-- The multiplicative complexity of the evolution algebra in its natural basis. -/
theorem multiplicative_eq (F : Type) [Field F] [CharZero F] :
    StraightLine.multiplicativeComplexity
      (Tensor.evolution F (Matrix.of ![![0, 1], ![1, 1]])).bilinearPolynomial = 2 :=
  le_antisymm (Tensor.multiplicativeComplexity_evolution_le F _)
    (Tensor.le_multiplicativeComplexity_of_linearIndependent _ id
      (Tensor.linearIndependent_of_intCertificate F (Tensor.evolution ℤ _) _
        (Tensor.evolution_eq_cast F _) id id id (Matrix.of ![![-1, 1], ![1, 0]]) 1 (by norm_num)
        (by decide +kernel)))

/-- The evolution algebra of the catalogue is the structure algebra of the integer evolution tensor. -/
theorem quadratic_bridge (F : Type) [Field F] :
    StraightLine.quadraticComplexity (bilinearPolynomials
      (evolutionAlgebraMultiplication 2 F (Matrix.of ![![0, 1], ![1, 1]]))) =
    StraightLine.quadraticComplexity
      (Tensor.evolution F ((Matrix.of ![![0, 1], ![1, 1]]) : Matrix (Fin 2) (Fin 2) ℤ)).bilinearPolynomial := by
  have ht : EvolutionAlgebras.tensor 2 F (Matrix.of ![![0, 1], ![1, 1]]) =
      Tensor.evolution F ((Matrix.of ![![0, 1], ![1, 1]]) : Matrix (Fin 2) (Fin 2) ℤ) := by
    funext a b c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [EvolutionAlgebras.tensor, Tensor.evolution]
  show StraightLine.quadraticComplexity (bilinearPolynomials
    (LinearMap.mul F (StructAlg F (EvolutionAlgebras.tensor 2 F (Matrix.of ![![0, 1], ![1, 1]]))))) = _
  rw [Phase1.quadraticComplexity_bilinearPolynomials_structAlg, ht]

theorem main (F : Type) [Field F] [CharZero F] :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.evolutionAlgebraMultiplication 2 F (Matrix.of ![![0, 1], ![1, 1]]))) = 2 := by
  rw [quadratic_bridge]
  apply le_antisymm
  · exact (Tensor.quadraticComplexity_le_tensorRank _).trans
      (tensorRank_le (Tensor.evolutionDecomposition F ((Matrix.of ![![0, 1], ![1, 1]]) : Matrix (Fin 2) (Fin 2) ℤ)))
  · exact (multiplicative_eq F).symm.le.trans
      (Tensor.multiplicativeComplexity_le_quadraticComplexity _)

end EvolutionAlgebras.R004711