import OpenTanuki.Catalogue.Hessian
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, a straight-line program for the bracket of the Heisenberg Lie algebra
of dimension 5 uses at least 4 operations, since the bracket form has Hessian rank 8. -/

namespace HeisenbergLieAlgebras.R004781

open OpenTanuki

/-- Over the complex numbers, every program for the bracket of the Heisenberg Lie algebra of
dimension 5 uses at least 4 operations. -/
theorem main :
    4 ≤ StraightLine.totalComplexity (Tensor.heisenberg ℂ 2).bilinearPolynomial := by
  have hl := Tensor.le_twice_multiplicativeComplexity_of_pairWitnesses ℂ (Tensor.heisenberg ℤ 2) _
      (Tensor.heisenberg_eq_cast ℂ 2) (μ := (![0, 0, 0, 0, 1] : Fin 5 → ℤ)) (r := 8)
      (![0, 1, 2, 3, 5, 6, 7, 8] : Fin 8 → Fin 10) (![7, 8, 5, 6, 2, 3, 0, 1] : Fin 8 → Fin 10)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ht := Tensor.multiplicativeComplexity_le_totalComplexity (Tensor.heisenberg ℂ 2)
  omega

end HeisenbergLieAlgebras.R004781
