import Catalogue.Support.JordanNonassociative

/-! The Kaplansky Jordan superalgebra `K_3` and its multiplication: O000235 (Kaplansky Jordan
superalgebra K3) and M000485 (Multiplication of the Kaplansky superalgebra K3).

The superalgebra `K_3` is given by its structure constants in the basis `e, z, w`, with the indices
`0, 1, 2`; the even part is spanned by `e` and the odd part by `z` and `w`. The record requires a
field `F` of characteristic other than `2`, here an invertible `2` (`[Invertible (2 : F)]`), and
`1/2` is its inverse `⅟2`. -/

namespace Catalogue

open OpenTanuki Module

/-- The grading of the basis `e, z, w` of `K_3`: `e` is even (`0`), and `z` and `w` are odd
(`1`). -/
def KaplanskyJordanSuperalgebraK3.parity : Fin 3 → ZMod 2 :=
  ![0, 1, 1]

/-- The structure constants of `K_3` in the basis `e, z, w` (indices `0, 1, 2`): the nonzero
products of basis elements are `e e := e`, `e z = z e := z / 2`, `e w = w e := w / 2`, `z w := e`,
and `w z := -e`. -/
def KaplanskyJordanSuperalgebraK3.tensor (F : Type*) [Field F]
    [Invertible (2 : F)] : Tensor 3 3 3 F :=
  fun a b c =>
    match (a : ℕ), (b : ℕ) with
    | 0, 0 => if (c : ℕ) = 0 then 1 else 0
    | 0, 1 | 1, 0 => if (c : ℕ) = 1 then ⅟2 else 0
    | 0, 2 | 2, 0 => if (c : ℕ) = 2 then ⅟2 else 0
    | 1, 2 => if (c : ℕ) = 0 then 1 else 0
    | 2, 1 => if (c : ℕ) = 0 then -1 else 0
    | _, _ => 0

/-- The Kaplansky Jordan superalgebra `K_3` over a field `F`, with even part `F e`, odd part
`F z ⊕ F w`, and the products `e e := e`, `e z = z e := z / 2`, `e w = w e := w / 2`, `z w := e`,
and `w z := -e`. -/
abbrev KaplanskyJordanSuperalgebraK3 (F : Type*) [Field F] [Invertible (2 : F)] : Type _ :=
  StructAlg F (KaplanskyJordanSuperalgebraK3.tensor F)

/-- The basis `e, z, w` of `K_3`. -/
noncomputable def KaplanskyJordanSuperalgebraK3.basis (F : Type*) [Field F] [Invertible (2 : F)] :
    Basis (Fin 3) F (KaplanskyJordanSuperalgebraK3 F) :=
  StructAlg.basis

/-- The multiplication of `K_3`, the bilinear map `(x, y) ↦ xy`. -/
noncomputable def kaplanskySuperalgebraMultiplication (F : Type*) [Field F] [Invertible (2 : F)] :
    KaplanskyJordanSuperalgebraK3 F →ₗ[F] KaplanskyJordanSuperalgebraK3 F →ₗ[F]
      KaplanskyJordanSuperalgebraK3 F :=
  LinearMap.mul F (KaplanskyJordanSuperalgebraK3 F)

end Catalogue
