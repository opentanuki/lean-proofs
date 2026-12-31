import Catalogue.EvolutionAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Catalogue.Evolution
import OpenTanuki.Catalogue.Hessian
import Catalogue.RankHelpers.BilinearQuantities

namespace EvolutionAlgebras.R004708
open OpenTanuki Catalogue

/-- The multiplicative complexity of the evolution algebra in its natural basis. -/
theorem multiplicative_eq (F : Type) [Field F] [CharZero F] :
    StraightLine.multiplicativeComplexity
      (Tensor.evolution F (Matrix.of ![![0, 0], ![1, 0]])).bilinearPolynomial = 1 :=
  le_antisymm
    ((StraightLine.multiplicativeComplexity_bilinearPolynomial_le _).trans
      (tensorRank_le (r := 1)
        ⟨fun _ => Pi.single 1 1, fun _ => Pi.single 1 1, fun _ k => ((Matrix.of ![![0, 0], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℤ) 1 k : F),
          by intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [Tensor.evolution]⟩))
    (Tensor.le_multiplicativeComplexity_of_intWitnesses F (Tensor.evolution ℤ _) _
      (Tensor.evolution_eq_cast F _) ![0] ![1] ![1] (by decide +kernel) (by decide +kernel))

/-- The evolution algebra of the catalogue is the structure algebra of the integer evolution tensor. -/
theorem quadratic_bridge (F : Type) [Field F] :
    StraightLine.quadraticComplexity (bilinearPolynomials
      (evolutionAlgebraMultiplication 2 F (Matrix.of ![![0, 0], ![1, 0]]))) =
    StraightLine.quadraticComplexity
      (Tensor.evolution F ((Matrix.of ![![0, 0], ![1, 0]]) : Matrix (Fin 2) (Fin 2) ℤ)).bilinearPolynomial := by
  have ht : EvolutionAlgebras.tensor 2 F (Matrix.of ![![0, 0], ![1, 0]]) =
      Tensor.evolution F ((Matrix.of ![![0, 0], ![1, 0]]) : Matrix (Fin 2) (Fin 2) ℤ) := by
    funext a b c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [EvolutionAlgebras.tensor, Tensor.evolution]
  show StraightLine.quadraticComplexity (bilinearPolynomials
    (LinearMap.mul F (StructAlg F (EvolutionAlgebras.tensor 2 F (Matrix.of ![![0, 0], ![1, 0]]))))) = _
  rw [Phase1.quadraticComplexity_bilinearPolynomials_structAlg, ht]

theorem main (F : Type) [Field F] [CharZero F] :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.evolutionAlgebraMultiplication 2 F (Matrix.of ![![0, 0], ![1, 0]]))) = 1 := by
  rw [quadratic_bridge]
  apply le_antisymm
  · exact (Tensor.quadraticComplexity_le_tensorRank _).trans
      ((Tensor.tensorRank_le_card_support (Tensor.evolution ℤ ((Matrix.of ![![0, 0], ![1, 0]]) : Matrix (Fin 2) (Fin 2) ℤ)) (Tensor.evolution F _)
        (fun u v o h => by rw [Tensor.evolution_eq_cast, h, Int.cast_zero])).trans (show _ ≤ 1 by decide +kernel))
  · exact (multiplicative_eq F).symm.le.trans
      (Tensor.multiplicativeComplexity_le_quadraticComplexity _)

end EvolutionAlgebras.R004708