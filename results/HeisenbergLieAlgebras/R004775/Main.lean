import OpenTanuki.Catalogue.Hessian
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, the bracket of the Heisenberg Lie algebra of dimension 3 has
multiplicative complexity 2: the bracket form has Hessian rank 4, and its 2 nonzero coefficients
give 2 products. -/

namespace HeisenbergLieAlgebras.R004775

open OpenTanuki

/-- Over the complex numbers, the bracket of the Heisenberg Lie algebra of dimension 3 has
multiplicative complexity 2. -/
theorem main :
    StraightLine.multiplicativeComplexity (Tensor.heisenberg ℂ 1).bilinearPolynomial = 2 := by
  have hl := Tensor.le_twice_multiplicativeComplexity_of_pairWitnesses ℂ (Tensor.heisenberg ℤ 1) _
      (Tensor.heisenberg_eq_cast ℂ 1) (μ := (![0, 0, 1] : Fin 3 → ℤ)) (r := 4)
      (![0, 1, 3, 4] : Fin 4 → Fin 6) (![4, 3, 1, 0] : Fin 4 → Fin 6)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hu := (StraightLine.multiplicativeComplexity_bilinearPolynomial_le _).trans
    ((Tensor.tensorRank_le_card_support (Tensor.heisenberg ℤ 1) (Tensor.heisenberg ℂ 1)
      (fun u v o h => by rw [Tensor.heisenberg_eq_cast, h, Int.cast_zero])).trans
      (show _ ≤ 2 by decide +kernel))
  omega

end HeisenbergLieAlgebras.R004775
