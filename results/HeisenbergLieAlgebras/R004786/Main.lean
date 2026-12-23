import OpenTanuki.Catalogue.Hessian
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, a straight-line program for the bracket of the Heisenberg Lie algebra
of dimension 7 uses at least 6 operations, since the bracket form has Hessian rank 12. -/

namespace HeisenbergLieAlgebras.R004786

open OpenTanuki

/-- Over the complex numbers, every program for the bracket of the Heisenberg Lie algebra of
dimension 7 uses at least 6 operations. -/
theorem main :
    6 ≤ StraightLine.totalComplexity (Tensor.heisenberg ℂ 3).bilinearPolynomial := by
  have hl := Tensor.le_twice_multiplicativeComplexity_of_pairWitnesses ℂ (Tensor.heisenberg ℤ 3) _
      (Tensor.heisenberg_eq_cast ℂ 3) (μ := (![0, 0, 0, 0, 0, 0, 1] : Fin 7 → ℤ)) (r := 12)
      (![0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12] : Fin 12 → Fin 14) (![10, 11, 12, 7, 8, 9, 3, 4, 5, 0, 1, 2] : Fin 12 → Fin 14)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ht := Tensor.multiplicativeComplexity_le_totalComplexity (Tensor.heisenberg ℂ 3)
  omega

end HeisenbergLieAlgebras.R004786
