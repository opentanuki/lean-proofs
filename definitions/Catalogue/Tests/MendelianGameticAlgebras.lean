import Catalogue.MendelianGameticAlgebras

/-! Checks of the Mendelian gametic algebra definitions against the records O000253, M000503,
M000775, M000776, and M000954, for `n = 3` over `ℚ`. The expected values were computed outside
Lean from the records' formulas: the products `e_i e_j = (e_i + e_j) / 2`, the square
`x^2 = ω(x) x`, the associator `(xy)z - x(yz)`, and the weight `ω(x) = ∑ i, x_i`, at
`x := (1, 2, -1)`, `y := (3, -1, 1/2)`, and `z := (2, 1, 1)`. -/

namespace Catalogue.Tests.MendelianGameticAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-- `2` is invertible in `ℚ`. -/
instance : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)

/-- The element `x`. -/
def x : MendelianGameticAlgebras 3 ℚ := ![1, 2, -1]

/-- The element `y`. -/
def y : MendelianGameticAlgebras 3 ℚ := ![3, -1, 1/2]

/-- The element `z`. -/
def z : MendelianGameticAlgebras 3 ℚ := ![2, 1, 1]

/-! The structure constants: `T i j k` is the coefficient of `e_k` in `e_i e_j`. -/

example : ∀ i j k : Fin 3, Tensor.gametic (R := ℚ) 3 i j k =
    (![![![1, 0, 0], ![1/2, 1/2, 0], ![1/2, 0, 1/2]],
      ![![1/2, 1/2, 0], ![0, 1, 0], ![0, 1/2, 1/2]],
      ![![1/2, 0, 1/2], ![0, 1/2, 1/2], ![0, 0, 1]]] : Fin 3 → Fin 3 → Fin 3 → ℚ) i j k := by
  decide +kernel

/-! The product, the square `ω(x) x = (2, 4, -2)`, the associator, and the weight. -/

example : StructAlg.equivFun (mendelianGameticMultiplication 3 ℚ x y) = ![17/4, 3/2, -3/4] := by
  decide +kernel

example (k : Fin 3) : eval x (mendelianGameticSquaring 3 ℚ k) = (![2, 4, -2] : Fin 3 → ℚ) k := by
  refine (StructAlg.eval_diagonalPolynomial_mul x k).trans (congrFun ?_ k)
  decide +kernel

example : StructAlg.equivFun (mendelianGameticAssociator 3 ℚ x y z) = ![0, -15/4, 15/4] := by
  decide +kernel

example : mendelianGameticWeight 3 ℚ x = ![2] := by
  decide +kernel

end Catalogue.Tests.MendelianGameticAlgebras
