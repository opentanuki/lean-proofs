import Catalogue.Support.LeibnizNilpotent
import OpenTanuki.Catalogue.LeibnizZinbiel

/-! The Zinbiel algebras `Z⁴₅(α)` and their maps: O000251 (Zinbiel algebras Z^4_5(α)), M000501
(Multiplication of the Zinbiel algebras Z^4_5(α)), M000771 (Zinbiel algebra Z^4_5(α) squaring), and
M000772 (Zinbiel algebra Z^4_5(α) commutator).

The algebra is given by its structure constants in the basis `e_1, e_2, e_3, e_4`, at the indices
`0, 1, 2, 3`, which agree with the library's tensor `Tensor.zinbielZ45`. The squaring map takes as
variables the coordinates of its input in this basis. Every product of three elements vanishes, so
the product is associative. -/

namespace Catalogue

open OpenTanuki Module

/-- The structure constants of `Z⁴₅(α)`: the only nonzero products of basis elements are
`e_1 e_1 := e_4`, `e_1 e_2 := α e_4`, `e_2 e_1 := -α e_4`, `e_2 e_2 := e_4`, and
`e_3 e_3 := e_4`. -/
def ZinbielAlgebrasZ45.tensor {R : Type*} [CommRing R] (α : R) : Tensor 4 4 4 R :=
  fun a b c =>
    if a = 0 ∧ b = 0 ∧ c = 3 then 1
    else if a = 0 ∧ b = 1 ∧ c = 3 then α
    else if a = 1 ∧ b = 0 ∧ c = 3 then -α
    else if a = 1 ∧ b = 1 ∧ c = 3 then 1
    else if a = 2 ∧ b = 2 ∧ c = 3 then 1
    else 0

/-- The Zinbiel algebra `Z⁴₅(α)` over a field `F`, for `α ∈ F`: the algebra with basis
`e_1, e_2, e_3, e_4` whose only nonzero products of basis elements are `e_1 e_1 := e_4`,
`e_1 e_2 := α e_4`, `e_2 e_1 := -α e_4`, `e_2 e_2 := e_4`, and `e_3 e_3 := e_4`. -/
abbrev ZinbielAlgebrasZ45 (F : Type*) [Field F] (α : F) : Type _ :=
  StructAlg F (ZinbielAlgebrasZ45.tensor α)

/-- The basis `e_1, e_2, e_3, e_4` of `Z⁴₅(α)`. -/
noncomputable def ZinbielAlgebrasZ45.basis (F : Type*) [Field F] (α : F) :
    Basis (Fin 4) F (ZinbielAlgebrasZ45 F α) :=
  StructAlg.basis

/-- The structure constants are the library's tensor `Tensor.zinbielZ45`. -/
theorem ZinbielAlgebrasZ45.tensor_eq {R : Type*} [CommRing R] (α : R) :
    ZinbielAlgebrasZ45.tensor α = Tensor.zinbielZ45 α := by
  funext a b c
  simp only [ZinbielAlgebrasZ45.tensor, Tensor.zinbielZ45]

/-- A product of basis elements is a combination of basis elements that annihilate every basis
element from both sides. -/
theorem ZinbielAlgebrasZ45.tensor_central {R : Type*} [CommRing R] (α : R) (a b c : Fin 4)
    (h : ZinbielAlgebrasZ45.tensor α a b c ≠ 0) (k l : Fin 4) :
    ZinbielAlgebrasZ45.tensor α c k l = 0 ∧ ZinbielAlgebrasZ45.tensor α k c l = 0 := by
  have hc : c = 3 := by
    simp only [ZinbielAlgebrasZ45.tensor] at h
    split_ifs at h <;> simp_all
  subst hc
  simp [ZinbielAlgebrasZ45.tensor]

/-- Every product of three elements of `Z⁴₅(α)` vanishes, so the product is associative. -/
theorem ZinbielAlgebrasZ45.mul_assoc (F : Type*) [Field F] (α : F)
    (x y z : ZinbielAlgebrasZ45 F α) :
    x * y * z = x * (y * z) := by
  rw [StructAlg.mul_mul_eq_zero fun a b c h k l =>
      (ZinbielAlgebrasZ45.tensor_central α a b c h k l).1,
    StructAlg.mul_mul_eq_zero' fun b c a h i l =>
      (ZinbielAlgebrasZ45.tensor_central α b c a h i l).2]

/-- `Z⁴₅(α)` is a nonunital associative ring. -/
instance ZinbielAlgebrasZ45.instNonUnitalRing (F : Type*) [Field F] (α : F) :
    NonUnitalRing (ZinbielAlgebrasZ45 F α) :=
  StructAlg.nonUnitalRing (ZinbielAlgebrasZ45.mul_assoc F α)

/-- The multiplication of `Z⁴₅(α)`, the bilinear map `(x, y) ↦ xy`. -/
noncomputable def zinbielZ45Multiplication (F : Type*) [Field F] (α : F) :
    ZinbielAlgebrasZ45 F α →ₗ[F] ZinbielAlgebrasZ45 F α →ₗ[F] ZinbielAlgebrasZ45 F α :=
  LinearMap.mul F (ZinbielAlgebrasZ45 F α)

/-- Squaring in `Z⁴₅(α)`, `x ↦ x^2 := xx`, which is `(x_1^2 + x_2^2 + x_3^2) e_4`: the coordinates
of `x^2` in the basis `e_1, e_2, e_3, e_4` as polynomials in the coordinates of `x`. -/
noncomputable def zinbielZ45Squaring (F : Type*) [Field F] (α : F) :
    Fin 4 → MvPolynomial (Fin 4) F :=
  diagonalPolynomial (ZinbielAlgebrasZ45.basis F α) (ZinbielAlgebrasZ45.basis F α)
    (LinearMap.mul F (ZinbielAlgebrasZ45 F α))

/-- The commutator of `Z⁴₅(α)`, the bilinear map `(x, y) ↦ [x, y] := xy - yx`, which is
`2α (x_1 y_2 - x_2 y_1) e_4`. -/
noncomputable def zinbielZ45Commutator (F : Type*) [Field F] (α : F) :
    ZinbielAlgebrasZ45 F α →ₗ[F] ZinbielAlgebrasZ45 F α →ₗ[F] ZinbielAlgebrasZ45 F α :=
  commutatorMap F (ZinbielAlgebrasZ45 F α)

end Catalogue
