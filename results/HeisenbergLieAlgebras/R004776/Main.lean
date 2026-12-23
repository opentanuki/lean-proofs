import OpenTanuki.Catalogue.Hessian
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, a straight-line program for the bracket of the Heisenberg Lie algebra
of dimension 3 uses at least 2 operations, since the bracket form has Hessian rank 4. -/

namespace HeisenbergLieAlgebras.R004776

open OpenTanuki

/-- Over the complex numbers, every program for the bracket of the Heisenberg Lie algebra of
dimension 3 uses at least 2 operations. -/
theorem main :
    2 ≤ StraightLine.totalComplexity (Tensor.heisenberg ℂ 1).bilinearPolynomial := by
  have hl := Tensor.le_twice_multiplicativeComplexity_of_pairWitnesses ℂ (Tensor.heisenberg ℤ 1) _
      (Tensor.heisenberg_eq_cast ℂ 1) (μ := (![0, 0, 1] : Fin 3 → ℤ)) (r := 4)
      (![0, 1, 3, 4] : Fin 4 → Fin 6) (![4, 3, 1, 0] : Fin 4 → Fin 6)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ht := Tensor.multiplicativeComplexity_le_totalComplexity (Tensor.heisenberg ℂ 1)
  omega

end HeisenbergLieAlgebras.R004776
