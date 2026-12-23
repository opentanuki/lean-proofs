import Catalogue.Support.LeibnizNilpotent
import OpenTanuki.Catalogue.LeibnizZinbiel

/-! The Leibniz algebras `L³₄(α)` and their maps: O000247 (Three-dimensional Leibniz algebras
L^3_4(α)), M000497 (Multiplication of the Leibniz algebras L^3_4(α)), M000760 (Leibniz algebra
L^3_4(α) squaring), M000761 (Leibniz algebra L^3_4(α) commutator), and M000762 (Leibniz algebra
L^3_4(α) associator).

The algebra is given by its structure constants in the basis `e_1, e_2, e_3`, at the indices
`0, 1, 2`, which agree with the library's tensor `Tensor.leibnizL34`. The squaring map takes as
variables the coordinates of its input in this basis. -/

namespace Catalogue

open OpenTanuki Module

/-- The structure constants of `L³₄(α)`: the only nonzero products of basis elements are
`e_1 e_3 := α e_1`, `e_2 e_3 := e_2`, `e_3 e_2 := -e_2`, and `e_3 e_3 := e_1`. -/
def LeibnizAlgebrasL34.tensor {R : Type*} [CommRing R] (α : R) : Tensor 3 3 3 R :=
  fun a b c =>
    if a = 0 ∧ b = 2 ∧ c = 0 then α
    else if a = 1 ∧ b = 2 ∧ c = 1 then 1
    else if a = 2 ∧ b = 1 ∧ c = 1 then -1
    else if a = 2 ∧ b = 2 ∧ c = 0 then 1
    else 0

/-- The Leibniz algebra `L³₄(α)` over a field `F`, for `α ∈ F`: the algebra with basis
`e_1, e_2, e_3` whose only nonzero products of basis elements are `e_1 e_3 := α e_1`,
`e_2 e_3 := e_2`, `e_3 e_2 := -e_2`, and `e_3 e_3 := e_1`. -/
abbrev LeibnizAlgebrasL34 (F : Type*) [Field F] (α : F) : Type _ :=
  StructAlg F (LeibnizAlgebrasL34.tensor α)

/-- The basis `e_1, e_2, e_3` of `L³₄(α)`. -/
noncomputable def LeibnizAlgebrasL34.basis (F : Type*) [Field F] (α : F) :
    Basis (Fin 3) F (LeibnizAlgebrasL34 F α) :=
  StructAlg.basis

/-- The structure constants are the library's tensor `Tensor.leibnizL34`. -/
theorem LeibnizAlgebrasL34.tensor_eq {R : Type*} [CommRing R] (α : R) :
    LeibnizAlgebrasL34.tensor α = Tensor.leibnizL34 α :=
  rfl

/-- The multiplication of `L³₄(α)`, the bilinear map `(x, y) ↦ xy`. -/
noncomputable def leibnizL34Multiplication (F : Type*) [Field F] (α : F) :
    LeibnizAlgebrasL34 F α →ₗ[F] LeibnizAlgebrasL34 F α →ₗ[F] LeibnizAlgebrasL34 F α :=
  LinearMap.mul F (LeibnizAlgebrasL34 F α)

/-- Squaring in `L³₄(α)`, `x ↦ x^2 := xx`: the coordinates of `x^2` in the basis `e_1, e_2, e_3`
as polynomials in the coordinates of `x`. -/
noncomputable def leibnizL34Squaring (F : Type*) [Field F] (α : F) :
    Fin 3 → MvPolynomial (Fin 3) F :=
  diagonalPolynomial (LeibnizAlgebrasL34.basis F α) (LeibnizAlgebrasL34.basis F α)
    (LinearMap.mul F (LeibnizAlgebrasL34 F α))

/-- The commutator of `L³₄(α)`, the bilinear map `(x, y) ↦ [x, y] := xy - yx`. -/
noncomputable def leibnizL34Commutator (F : Type*) [Field F] (α : F) :
    LeibnizAlgebrasL34 F α →ₗ[F] LeibnizAlgebrasL34 F α →ₗ[F] LeibnizAlgebrasL34 F α :=
  commutatorMap F (LeibnizAlgebrasL34 F α)

/-- The associator of `L³₄(α)`, the trilinear map `(x, y, z) ↦ (x, y, z) := (xy)z - x(yz)`. -/
noncomputable def leibnizL34Associator (F : Type*) [Field F] (α : F) :
    LeibnizAlgebrasL34 F α →ₗ[F] LeibnizAlgebrasL34 F α →ₗ[F] LeibnizAlgebrasL34 F α →ₗ[F]
      LeibnizAlgebrasL34 F α :=
  associatorMap F (LeibnizAlgebrasL34 F α)

end Catalogue
