import OpenTanuki.Catalogue.Hessian
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, the bracket of the Heisenberg Lie algebra of dimension 7 has
multiplicative complexity 6: the bracket form has Hessian rank 12, and its 6 nonzero coefficients
give 6 products. -/

namespace HeisenbergLieAlgebras.R004785

open OpenTanuki

/-- Over the complex numbers, the bracket of the Heisenberg Lie algebra of dimension 7 has
multiplicative complexity 6. -/
theorem main :
    StraightLine.multiplicativeComplexity (Tensor.heisenberg ℂ 3).bilinearPolynomial = 6 := by
  have hl := Tensor.le_twice_multiplicativeComplexity_of_pairWitnesses ℂ (Tensor.heisenberg ℤ 3) _
      (Tensor.heisenberg_eq_cast ℂ 3) (μ := (![0, 0, 0, 0, 0, 0, 1] : Fin 7 → ℤ)) (r := 12)
      (![0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12] : Fin 12 → Fin 14) (![10, 11, 12, 7, 8, 9, 3, 4, 5, 0, 1, 2] : Fin 12 → Fin 14)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hu := (StraightLine.multiplicativeComplexity_bilinearPolynomial_le _).trans
    ((Tensor.tensorRank_le_card_support (Tensor.heisenberg ℤ 3) (Tensor.heisenberg ℂ 3)
      (fun u v o h => by rw [Tensor.heisenberg_eq_cast, h, Int.cast_zero])).trans
      (show _ ≤ 6 by decide +kernel))
  omega

end HeisenbergLieAlgebras.R004785
