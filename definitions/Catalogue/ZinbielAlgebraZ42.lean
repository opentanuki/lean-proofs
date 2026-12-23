import Catalogue.Support.LeibnizNilpotent

/-! The Zinbiel algebra `Z⁴₂` and its maps: O000248 (Zinbiel algebra Z^4_2), M000498 (Multiplication
of the Zinbiel algebra Z^4_2), M000763 (Zinbiel algebra Z^4_2 squaring), M000764 (Zinbiel algebra
Z^4_2 commutator), and M000765 (Zinbiel algebra Z^4_2 associator).

The algebra is given by its structure constants in the basis `e_1, e_2, e_3, e_4`, at the indices
`0, 1, 2, 3`. The squaring map takes as variables the coordinates of its input in this basis. -/

namespace Catalogue

open OpenTanuki Module

/-- The structure constants of `Z⁴₂`: the only nonzero products of basis elements are
`e_1 e_1 := e_3`, `e_1 e_3 := e_4`, `e_2 e_2 := e_4`, and `e_3 e_1 := 2 e_4`. -/
def ZinbielAlgebraZ42.tensor (R : Type*) [CommRing R] : Tensor 4 4 4 R :=
  fun a b c =>
    if a = 0 ∧ b = 0 ∧ c = 2 then 1
    else if a = 0 ∧ b = 2 ∧ c = 3 then 1
    else if a = 1 ∧ b = 1 ∧ c = 3 then 1
    else if a = 2 ∧ b = 0 ∧ c = 3 then 2
    else 0

/-- The Zinbiel algebra `Z⁴₂` over a field `F`: the algebra with basis `e_1, e_2, e_3, e_4`
whose only nonzero products of basis elements are `e_1 e_1 := e_3`, `e_1 e_3 := e_4`,
`e_2 e_2 := e_4`, and `e_3 e_1 := 2 e_4`. -/
abbrev ZinbielAlgebraZ42 (F : Type*) [Field F] : Type _ :=
  StructAlg F (ZinbielAlgebraZ42.tensor F)

/-- The basis `e_1, e_2, e_3, e_4` of `Z⁴₂`. -/
noncomputable def ZinbielAlgebraZ42.basis (F : Type*) [Field F] :
    Basis (Fin 4) F (ZinbielAlgebraZ42 F) :=
  StructAlg.basis

/-- The multiplication of `Z⁴₂`, the bilinear map `(x, y) ↦ xy`. -/
noncomputable def zinbielZ42Multiplication (F : Type*) [Field F] :
    ZinbielAlgebraZ42 F →ₗ[F] ZinbielAlgebraZ42 F →ₗ[F] ZinbielAlgebraZ42 F :=
  LinearMap.mul F (ZinbielAlgebraZ42 F)

/-- Squaring in `Z⁴₂`, `x ↦ x^2 := xx`: the coordinates of `x^2` in the basis
`e_1, e_2, e_3, e_4` as polynomials in the coordinates of `x`. -/
noncomputable def zinbielZ42Squaring (F : Type*) [Field F] :
    Fin 4 → MvPolynomial (Fin 4) F :=
  diagonalPolynomial (ZinbielAlgebraZ42.basis F) (ZinbielAlgebraZ42.basis F)
    (LinearMap.mul F (ZinbielAlgebraZ42 F))

/-- The commutator of `Z⁴₂`, the bilinear map `(x, y) ↦ [x, y] := xy - yx`. -/
noncomputable def zinbielZ42Commutator (F : Type*) [Field F] :
    ZinbielAlgebraZ42 F →ₗ[F] ZinbielAlgebraZ42 F →ₗ[F] ZinbielAlgebraZ42 F :=
  commutatorMap F (ZinbielAlgebraZ42 F)

/-- The associator of `Z⁴₂`, the trilinear map
`(x, y, z) ↦ (x, y, z) := (xy)z - x(yz)`. -/
noncomputable def zinbielZ42Associator (F : Type*) [Field F] :
    ZinbielAlgebraZ42 F →ₗ[F] ZinbielAlgebraZ42 F →ₗ[F]
      ZinbielAlgebraZ42 F →ₗ[F] ZinbielAlgebraZ42 F :=
  associatorMap F (ZinbielAlgebraZ42 F)

end Catalogue
