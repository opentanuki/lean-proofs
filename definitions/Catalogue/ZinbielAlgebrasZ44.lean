import Catalogue.Support.LeibnizNilpotent
import OpenTanuki.Catalogue.LeibnizZinbiel

/-! The Zinbiel algebras `Z⁴₄(α)` and their maps: O000250 (Zinbiel algebras Z^4_4(α)), M000500
(Multiplication of the Zinbiel algebras Z^4_4(α)), M000769 (Zinbiel algebra Z^4_4(α) squaring), and
M000770 (Zinbiel algebra Z^4_4(α) commutator).

The algebra is given by its structure constants in the basis `e_1, e_2, e_3, e_4`, at the indices
`0, 1, 2, 3`, which agree with the library's tensor `Tensor.zinbielZ44`. The squaring map takes as
variables the coordinates of its input in this basis. Every product of three elements vanishes, so
the product is associative. -/

namespace Catalogue

open OpenTanuki Module

/-- The structure constants of `Z⁴₄(α)`: the only nonzero products of basis elements are
`e_1 e_1 := e_3`, `e_1 e_2 := e_4`, `e_2 e_1 := -α e_3`, and `e_2 e_2 := -e_4`. -/
def ZinbielAlgebrasZ44.tensor {R : Type*} [CommRing R] (α : R) : Tensor 4 4 4 R :=
  fun a b c =>
    if a = 0 ∧ b = 0 ∧ c = 2 then 1
    else if a = 0 ∧ b = 1 ∧ c = 3 then 1
    else if a = 1 ∧ b = 0 ∧ c = 2 then -α
    else if a = 1 ∧ b = 1 ∧ c = 3 then -1
    else 0

/-- The Zinbiel algebra `Z⁴₄(α)` over a field `F`, for `α ∈ F`: the algebra with basis
`e_1, e_2, e_3, e_4` whose only nonzero products of basis elements are `e_1 e_1 := e_3`,
`e_1 e_2 := e_4`, `e_2 e_1 := -α e_3`, and `e_2 e_2 := -e_4`. -/
abbrev ZinbielAlgebrasZ44 (F : Type*) [Field F] (α : F) : Type _ :=
  StructAlg F (ZinbielAlgebrasZ44.tensor α)

/-- The basis `e_1, e_2, e_3, e_4` of `Z⁴₄(α)`. -/
noncomputable def ZinbielAlgebrasZ44.basis (F : Type*) [Field F] (α : F) :
    Basis (Fin 4) F (ZinbielAlgebrasZ44 F α) :=
  StructAlg.basis

/-- The structure constants are the library's tensor `Tensor.zinbielZ44`. -/
theorem ZinbielAlgebrasZ44.tensor_eq {R : Type*} [CommRing R] (α : R) :
    ZinbielAlgebrasZ44.tensor α = Tensor.zinbielZ44 α := by
  funext a b c
  simp only [ZinbielAlgebrasZ44.tensor, Tensor.zinbielZ44]

/-- A product of basis elements is a combination of basis elements that annihilate every basis
element from both sides. -/
theorem ZinbielAlgebrasZ44.tensor_central {R : Type*} [CommRing R] (α : R) (a b c : Fin 4)
    (h : ZinbielAlgebrasZ44.tensor α a b c ≠ 0) (k l : Fin 4) :
    ZinbielAlgebrasZ44.tensor α c k l = 0 ∧ ZinbielAlgebrasZ44.tensor α k c l = 0 := by
  have hc : c = 2 ∨ c = 3 := by
    simp only [ZinbielAlgebrasZ44.tensor] at h
    split_ifs at h <;> simp_all
  rcases hc with rfl | rfl <;> simp [ZinbielAlgebrasZ44.tensor]

/-- Every product of three elements of `Z⁴₄(α)` vanishes, so the product is associative. -/
theorem ZinbielAlgebrasZ44.mul_assoc (F : Type*) [Field F] (α : F)
    (x y z : ZinbielAlgebrasZ44 F α) :
    x * y * z = x * (y * z) := by
  rw [StructAlg.mul_mul_eq_zero fun a b c h k l =>
      (ZinbielAlgebrasZ44.tensor_central α a b c h k l).1,
    StructAlg.mul_mul_eq_zero' fun b c a h i l =>
      (ZinbielAlgebrasZ44.tensor_central α b c a h i l).2]

/-- `Z⁴₄(α)` is a nonunital associative ring. -/
instance ZinbielAlgebrasZ44.instNonUnitalRing (F : Type*) [Field F] (α : F) :
    NonUnitalRing (ZinbielAlgebrasZ44 F α) :=
  StructAlg.nonUnitalRing (ZinbielAlgebrasZ44.mul_assoc F α)

/-- The multiplication of `Z⁴₄(α)`, the bilinear map `(x, y) ↦ xy`. -/
noncomputable def zinbielZ44Multiplication (F : Type*) [Field F] (α : F) :
    ZinbielAlgebrasZ44 F α →ₗ[F] ZinbielAlgebrasZ44 F α →ₗ[F] ZinbielAlgebrasZ44 F α :=
  LinearMap.mul F (ZinbielAlgebrasZ44 F α)

/-- Squaring in `Z⁴₄(α)`, `x ↦ x^2 := xx`, which is
`(x_1^2 - α x_1 x_2) e_3 + (x_1 x_2 - x_2^2) e_4`: the coordinates of `x^2` in the basis
`e_1, e_2, e_3, e_4` as polynomials in the coordinates of `x`. -/
noncomputable def zinbielZ44Squaring (F : Type*) [Field F] (α : F) :
    Fin 4 → MvPolynomial (Fin 4) F :=
  diagonalPolynomial (ZinbielAlgebrasZ44.basis F α) (ZinbielAlgebrasZ44.basis F α)
    (LinearMap.mul F (ZinbielAlgebrasZ44 F α))

/-- The commutator of `Z⁴₄(α)`, the bilinear map `(x, y) ↦ [x, y] := xy - yx`, which is
`(x_1 y_2 - x_2 y_1)(α e_3 + e_4)`. -/
noncomputable def zinbielZ44Commutator (F : Type*) [Field F] (α : F) :
    ZinbielAlgebrasZ44 F α →ₗ[F] ZinbielAlgebrasZ44 F α →ₗ[F] ZinbielAlgebrasZ44 F α :=
  commutatorMap F (ZinbielAlgebrasZ44 F α)

end Catalogue
