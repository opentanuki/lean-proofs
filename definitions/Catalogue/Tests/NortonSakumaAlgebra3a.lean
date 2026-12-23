import Catalogue.NortonSakumaAlgebra3a

/-! Checks of the definitions of the Norton-Sakuma algebra `3A` against the records O000222,
M000472, M000706, and M000707 over `ℚ`. The expected values were computed outside Lean from the
products listed in the record O000222: the full multiplication table in the basis
`a_{-1}, a_0, a_1, u_ρ`, the product, the square, and the associator `(xy)z - x(yz)` at
`x := (1, 2, -1, 3)`, `y := (2, -1, 1/2, 1)`, and `z := (1, 0, 2, -1)`, and the identity element
`16/21 (a_{-1} + a_0 + a_1) + 9/14 u_ρ` that the record states. -/

namespace Catalogue.Tests.NortonSakumaAlgebra3a

open Catalogue OpenTanuki MvPolynomial Module

/-- The element `x`. -/
def x : NortonSakumaAlgebra3a ℚ := ![1, 2, -1, 3]

/-- The element `y`. -/
def y : NortonSakumaAlgebra3a ℚ := ![2, -1, 1/2, 1]

/-- The element `z`. -/
def z : NortonSakumaAlgebra3a ℚ := ![1, 0, 2, -1]

/-- The identity element `16/21 (a_{-1} + a_0 + a_1) + 9/14 u_ρ`. -/
def e : NortonSakumaAlgebra3a ℚ := ![16/21, 16/21, 16/21, 9/14]

/-! The structure constants: `T a b c` is the coefficient of the `c`-th basis element in the
product of the `a`-th and the `b`-th. -/

example : ∀ a b c : Fin 4, NortonSakumaAlgebra3a.tensor ℚ a b c =
    (![![![1, 0, 0, 0], ![1/16, 1/16, 1/32, -135/2048], ![1/16, 1/32, 1/16, -135/2048], ![2/9, -1/9, -1/9, 5/32]],
      ![![1/16, 1/16, 1/32, -135/2048], ![0, 1, 0, 0], ![1/32, 1/16, 1/16, -135/2048], ![-1/9, 2/9, -1/9, 5/32]],
      ![![1/16, 1/32, 1/16, -135/2048], ![1/32, 1/16, 1/16, -135/2048], ![0, 0, 1, 0], ![-1/9, -1/9, 2/9, 5/32]],
      ![![2/9, -1/9, -1/9, 5/32], ![-1/9, 2/9, -1/9, 5/32], ![-1/9, -1/9, 2/9, 5/32], ![0, 0, 0, 1]]] :
      Fin 4 → Fin 4 → Fin 4 → ℚ) a b c := by
  decide +kernel

/-! The element `e` is a two-sided identity. -/

example : ∀ b : Fin 4, StructAlg.equivFun (e * (StructAlg.equivFun.symm (Pi.single b 1) : NortonSakumaAlgebra3a ℚ)) =
    Pi.single b 1 ∧ StructAlg.equivFun ((StructAlg.equivFun.symm (Pi.single b 1) : NortonSakumaAlgebra3a ℚ) * e) =
    Pi.single b 1 := by
  decide +kernel

/-! The product, squaring, and the associator. -/

example : StructAlg.equivFun (nortonSakuma3aMultiplication ℚ x y) =
    ![1085/288, -1607/576, -67/72, 15503/4096] := by
  decide +kernel

example (k : Fin 4) : eval x (nortonSakuma3aSquaring ℚ k) =
    (![5/3, 317/48, -31/12, 11271/1024] : Fin 4 → ℚ) k := by
  refine (StructAlg.eval_diagonalPolynomial_mul x k).trans (congrFun ?_ k)
  decide +kernel

example : StructAlg.equivFun (nortonSakuma3aAssociator ℚ x y z) =
    ![16913/110592, 8477/110592, 289/13824, -2565/16384] := by
  decide +kernel

end Catalogue.Tests.NortonSakumaAlgebra3a
