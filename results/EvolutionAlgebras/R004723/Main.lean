import Catalogue.EvolutionAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Catalogue.Evolution
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.Hessian

namespace EvolutionAlgebras.R004723
open OpenTanuki Catalogue

/-- The multiplicative complexity of the evolution algebra in its natural basis. -/
theorem multiplicative_eq (F : Type) [Field F] [CharZero F] :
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

/-- The evolution algebra of the catalogue is the structure algebra of the integer evolution tensor. -/
theorem quadratic_bridge (F : Type) [Field F] :
    StraightLine.quadraticComplexity (bilinearPolynomials
      (evolutionAlgebraMultiplication 3 F (Matrix.of ![![0, 0, 1], ![0, 0, 1], ![0, 0, 0]]))) =
    StraightLine.quadraticComplexity
      (Tensor.evolution F ((Matrix.of ![![0, 0, 1], ![0, 0, 1], ![0, 0, 0]]) : Matrix (Fin 3) (Fin 3) ℤ)).bilinearPolynomial := by
  have ht : EvolutionAlgebras.tensor 3 F (Matrix.of ![![0, 0, 1], ![0, 0, 1], ![0, 0, 0]]) =
      Tensor.evolution F ((Matrix.of ![![0, 0, 1], ![0, 0, 1], ![0, 0, 0]]) : Matrix (Fin 3) (Fin 3) ℤ) := by
    funext a b c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [EvolutionAlgebras.tensor, Tensor.evolution]
  show StraightLine.quadraticComplexity (bilinearPolynomials
    (LinearMap.mul F (StructAlg F (EvolutionAlgebras.tensor 3 F (Matrix.of ![![0, 0, 1], ![0, 0, 1], ![0, 0, 0]]))))) = _
  rw [Phase1.quadraticComplexity_bilinearPolynomials_structAlg, ht]

theorem main (F : Type) [Field F] [CharZero F] :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.evolutionAlgebraMultiplication 3 F (Matrix.of ![![0, 0, 1], ![0, 0, 1], ![0, 0, 0]]))) = 2 := by
  rw [quadratic_bridge]
  apply le_antisymm
  · exact (Tensor.quadraticComplexity_le_tensorRank _).trans
      ((Tensor.tensorRank_le_card_support (Tensor.evolution ℤ ((Matrix.of ![![0, 0, 1], ![0, 0, 1], ![0, 0, 0]]) : Matrix (Fin 3) (Fin 3) ℤ)) (Tensor.evolution F _)
        (fun u v o h => by rw [Tensor.evolution_eq_cast, h, Int.cast_zero])).trans (show _ ≤ 2 by decide +kernel))
  · exact (multiplicative_eq F).symm.le.trans
      (Tensor.multiplicativeComplexity_le_quadraticComplexity _)

end EvolutionAlgebras.R004723