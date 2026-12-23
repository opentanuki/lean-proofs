import Catalogue.MendelianZygoticAlgebras

/-! Checks of the Mendelian zygotic algebra definitions against the records O000254, M000504,
M000777, M000778, and M000955, for `n = 3` over `ℚ`, where the basis is
`e_11, e_12, e_13, e_22, e_23, e_33`. The expected values were computed outside Lean from the
records' formulas: the products `e_ij e_kl = (e_ik + e_il + e_jk + e_jl) / 4`, the square, the
associator `(xy)z - x(yz)`, and the weight `∑_{i ≤ j} x_ij`, at `x := (1, 2, -1, 3, 0, 1/2)`,
`y := (2, -1, 1, 1, 1, -2)`, and `z := (1, 1, 0, 2, -1, 1)`. -/

namespace Catalogue.Tests.MendelianZygoticAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-- `2` is invertible in `ℚ`. -/
instance : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)

/-- The element `x`. -/
def x : MendelianZygoticAlgebras 3 ℚ := ![1, 2, -1, 3, 0, 1/2]

/-- The element `y`. -/
def y : MendelianZygoticAlgebras 3 ℚ := ![2, -1, 1, 1, 1, -2]

/-- The element `z`. -/
def z : MendelianZygoticAlgebras 3 ℚ := ![1, 1, 0, 2, -1, 1]

/-! The genotypes of the basis, with alleles numbered from `0`. -/

example : (List.finRange 6).map (fun a => Zygotic.genotype 3 (Fin.cast
    (MendelianZygoticAlgebras.dim_eq 3) a)) = [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)] := by
  decide +kernel

/-! The structure constants: `T a b c` is the coefficient of the `c`-th genotype in the product
of the `a`-th and the `b`-th. -/

example : ∀ a b c : Fin 6, MendelianZygoticAlgebras.tensor 3 ℚ a b c =
    (![![![1, 0, 0, 0, 0, 0], ![1/2, 1/2, 0, 0, 0, 0], ![1/2, 0, 1/2, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 1/2, 1/2, 0, 0, 0], ![0, 0, 1, 0, 0, 0]],
      ![![1/2, 1/2, 0, 0, 0, 0], ![1/4, 1/2, 0, 1/4, 0, 0], ![1/4, 1/4, 1/4, 0, 1/4, 0], ![0, 1/2, 0, 1/2, 0, 0], ![0, 1/4, 1/4, 1/4, 1/4, 0], ![0, 0, 1/2, 0, 1/2, 0]],
      ![![1/2, 0, 1/2, 0, 0, 0], ![1/4, 1/4, 1/4, 0, 1/4, 0], ![1/4, 0, 1/2, 0, 0, 1/4], ![0, 1/2, 0, 0, 1/2, 0], ![0, 1/4, 1/4, 0, 1/4, 1/4], ![0, 0, 1/2, 0, 0, 1/2]],
      ![![0, 1, 0, 0, 0, 0], ![0, 1/2, 0, 1/2, 0, 0], ![0, 1/2, 0, 0, 1/2, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 1/2, 1/2, 0], ![0, 0, 0, 0, 1, 0]],
      ![![0, 1/2, 1/2, 0, 0, 0], ![0, 1/4, 1/4, 1/4, 1/4, 0], ![0, 1/4, 1/4, 0, 1/4, 1/4], ![0, 0, 0, 1/2, 1/2, 0], ![0, 0, 0, 1/4, 1/2, 1/4], ![0, 0, 0, 0, 1/2, 1/2]],
      ![![0, 0, 1, 0, 0, 0], ![0, 0, 1/2, 0, 1/2, 0], ![0, 0, 1/2, 0, 0, 1/2], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 1/2, 1/2], ![0, 0, 0, 0, 0, 1]]] :
      Fin 6 → Fin 6 → Fin 6 → ℚ) a b c := by
  decide +kernel

/-! The product, the square, the associator, and the weight. -/

example : StructAlg.equivFun (mendelianZygoticMultiplication 3 ℚ x y) =
    ![3, 19/2, -3/2, 4, -4, 0] := by
  decide +kernel

example (k : Fin 6) : eval x (mendelianZygoticSquaring 3 ℚ k) =
    (![9/4, 12, 0, 16, 0, 0] : Fin 6 → ℚ) k := by
  refine (StructAlg.eval_diagonalPolynomial_mul x k).trans (congrFun ?_ k)
  decide +kernel

example : StructAlg.equivFun (mendelianZygoticAssociator 3 ℚ x y z) =
    ![9/4, -31/8, 13/8, -5/2, 31/8, -11/8] := by
  decide +kernel

example : mendelianZygoticWeight 3 ℚ x = ![11/2] := by
  decide +kernel

end Catalogue.Tests.MendelianZygoticAlgebras
