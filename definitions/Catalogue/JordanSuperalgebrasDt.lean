import Catalogue.Support.JordanNonassociative

/-! The Jordan superalgebras `D_t` and their multiplication: O000236 (Jordan superalgebras D_t)
and M000486 (Multiplication of the Jordan superalgebras D_t).

The superalgebra `D_t` is given by its structure constants in the basis `e_1, e_2, z, w`, with the
indices `0, 1, 2, 3`; the even part is spanned by `e_1` and `e_2` and the odd part by `z` and `w`.
The record requires a field `F` of characteristic other than `2`, here an
invertible `2` (`[Invertible (2 : F)]`), and `1/2` is its inverse `⅟2`. -/

namespace Catalogue

open OpenTanuki Module

/-- The grading of the basis `e_1, e_2, z, w` of `D_t`: `e_1` and `e_2` are even (`0`), and `z`
and `w` are odd (`1`). -/
def JordanSuperalgebrasDt.parity : Fin 4 → ZMod 2 :=
  ![0, 0, 1, 1]

/-- The structure constants of `D_t` in the basis `e_1, e_2, z, w` (indices `0` to `3`): the
nonzero products of basis elements are `e_1 e_1 := e_1`, `e_2 e_2 := e_2`, `e_i z = z e_i := z / 2`
and `e_i w = w e_i := w / 2` for `i = 1, 2`, `z w := e_1 + t e_2`, and `w z := -(e_1 + t e_2)`. -/
def JordanSuperalgebrasDt.tensor (F : Type*) [Field F]
    [Invertible (2 : F)] (t : F) : Tensor 4 4 4 F :=
  fun a b c =>
    match (a : ℕ), (b : ℕ) with
    | 0, 0 => if (c : ℕ) = 0 then 1 else 0
    | 1, 1 => if (c : ℕ) = 1 then 1 else 0
    | 0, 2 | 1, 2 | 2, 0 | 2, 1 => if (c : ℕ) = 2 then ⅟2 else 0
    | 0, 3 | 1, 3 | 3, 0 | 3, 1 => if (c : ℕ) = 3 then ⅟2 else 0
    | 2, 3 => if (c : ℕ) = 0 then 1 else if (c : ℕ) = 1 then t else 0
    | 3, 2 => if (c : ℕ) = 0 then -1 else if (c : ℕ) = 1 then -t else 0
    | _, _ => 0

/-- The Jordan superalgebra `D_t` over a field `F`, for `t ∈ F`, with even part `F e_1 ⊕ F e_2`, odd
part `F z ⊕ F w`, and the products `e_1 e_1 := e_1`, `e_2 e_2 := e_2`, `e_i z = z e_i := z / 2`,
`e_i w = w e_i := w / 2`, `z w := e_1 + t e_2`, and `w z := -(e_1 + t e_2)`. -/
abbrev JordanSuperalgebrasDt (F : Type*) [Field F] [Invertible (2 : F)] (t : F) : Type _ :=
  StructAlg F (JordanSuperalgebrasDt.tensor F t)

/-- The basis `e_1, e_2, z, w` of `D_t`. -/
noncomputable def JordanSuperalgebrasDt.basis (F : Type*) [Field F] [Invertible (2 : F)] (t : F) :
    Basis (Fin 4) F (JordanSuperalgebrasDt F t) :=
  StructAlg.basis

/-- The multiplication of `D_t`, the bilinear map `(x, y) ↦ xy`. -/
noncomputable def jordanSuperalgebraDtMultiplication (F : Type*) [Field F]
    [Invertible (2 : F)] (t : F) :
    JordanSuperalgebrasDt F t →ₗ[F] JordanSuperalgebrasDt F t →ₗ[F] JordanSuperalgebrasDt F t :=
  LinearMap.mul F (JordanSuperalgebrasDt F t)

end Catalogue
