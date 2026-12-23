import Catalogue.EvolutionAlgebras

/-! Checks of the evolution algebra definitions against the records O000252, M000502, M000773,
M000774, and M000957, for `d = 3` and `A := ((1, 2, 0), (-1, 3, 1/2), (5, 0, 2))` over `ℚ`. The
expected values were computed outside Lean from the records' formulas: the products
`e_i e_i = ∑ j, a_ij e_j` and `e_i e_j = 0`, the square `∑ i j, x_i^2 a_ij e_j`, the associator
`(xy)z - x(yz)`, and the evolution operator `∑ i j, x_i a_ij e_j`, at `x := (1, 2, -1)`,
`y := (3, -1, 1/2)`, and `z := (2, 1, 1)`. -/

namespace Catalogue.Tests.EvolutionAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-- The structure matrix of the checks. -/
def A : Matrix (Fin 3) (Fin 3) ℚ := !![1, 2, 0; -1, 3, 1/2; 5, 0, 2]

/-- The element `x`. -/
def x : EvolutionAlgebras 3 ℚ A := ![1, 2, -1]

/-- The element `y`. -/
def y : EvolutionAlgebras 3 ℚ A := ![3, -1, 1/2]

/-- The element `z`. -/
def z : EvolutionAlgebras 3 ℚ A := ![2, 1, 1]

/-! The structure constants: `T i j k` is the coefficient of `e_k` in `e_i e_j`. -/

example : ∀ i j k : Fin 3, EvolutionAlgebras.tensor 3 ℚ A i j k =
    (![![![1, 2, 0], ![0, 0, 0], ![0, 0, 0]],
      ![![0, 0, 0], ![-1, 3, 1/2], ![0, 0, 0]],
      ![![0, 0, 0], ![0, 0, 0], ![5, 0, 2]]] : Fin 3 → Fin 3 → Fin 3 → ℚ) i j k := by
  decide +kernel

/-! The product, squaring, the associator, and the evolution operator at `x`, `y`, and `z`. -/

example : StructAlg.equivFun (evolutionAlgebraMultiplication 3 ℚ A x y) = ![5/2, 0, -2] := by
  decide +kernel

example (k : Fin 3) : eval x (evolutionAlgebraSquaring 3 ℚ A k) = (![2, 14, 4] : Fin 3 → ℚ) k := by
  refine (StructAlg.eval_diagonalPolynomial_mul x k).trans (congrFun ?_ k)
  decide +kernel

example : StructAlg.equivFun (evolutionAlgebraAssociator 3 ℚ A x y z) = ![6, -63, -12] := by
  decide +kernel

example : StructAlg.equivFun (evolutionAlgebraEvolutionOperator 3 ℚ A x) = ![-6, 8, -1] := by
  rw [evolutionAlgebraEvolutionOperator, Basis.constr_apply_fintype]
  simp only [EvolutionAlgebras.basis, Basis.equivFun_apply, StructAlg.basis_repr,
    StructAlg.basis_eq_single]
  decide +kernel

end Catalogue.Tests.EvolutionAlgebras
