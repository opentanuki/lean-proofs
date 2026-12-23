import OpenTanuki.Catalogue.Hessian
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, the bracket of the Heisenberg Lie algebra of dimension 5 has
multiplicative complexity 4: the bracket form has Hessian rank 8, and its 4 nonzero coefficients
give 4 products. -/

namespace HeisenbergLieAlgebras.R004780

open OpenTanuki

/-- Over the complex numbers, the bracket of the Heisenberg Lie algebra of dimension 5 has
multiplicative complexity 4. -/
theorem main :
    StraightLine.multiplicativeComplexity (Tensor.heisenberg ℂ 2).bilinearPolynomial = 4 := by
  have hl := Tensor.le_twice_multiplicativeComplexity_of_pairWitnesses ℂ (Tensor.heisenberg ℤ 2) _
      (Tensor.heisenberg_eq_cast ℂ 2) (μ := (![0, 0, 0, 0, 1] : Fin 5 → ℤ)) (r := 8)
      (![0, 1, 2, 3, 5, 6, 7, 8] : Fin 8 → Fin 10) (![7, 8, 5, 6, 2, 3, 0, 1] : Fin 8 → Fin 10)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hu := (StraightLine.multiplicativeComplexity_bilinearPolynomial_le _).trans
    ((Tensor.tensorRank_le_card_support (Tensor.heisenberg ℤ 2) (Tensor.heisenberg ℂ 2)
      (fun u v o h => by rw [Tensor.heisenberg_eq_cast, h, Int.cast_zero])).trans
      (show _ ≤ 4 by decide +kernel))
  omega

end HeisenbergLieAlgebras.R004780
