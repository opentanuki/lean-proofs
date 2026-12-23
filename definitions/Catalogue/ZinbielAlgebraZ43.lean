import Catalogue.Support.LeibnizNilpotent

/-! The Zinbiel algebra `Z⁴₃` and its maps: O000249 (Zinbiel algebra Z^4_3), M000499 (Multiplication
of the Zinbiel algebra Z^4_3), M000766 (Zinbiel algebra Z^4_3 squaring), M000767 (Zinbiel algebra
Z^4_3 commutator), and M000768 (Zinbiel algebra Z^4_3 associator).

The algebra is given by its structure constants in the basis `e_1, e_2, e_3, e_4`, at the indices
`0, 1, 2, 3`. The squaring map takes as variables the coordinates of its input in this basis. -/

namespace Catalogue

open OpenTanuki Module

/-- The structure constants of `Z⁴₃`: the only nonzero products of basis elements are
`e_1 e_2 := e_3`, `e_1 e_3 := e_4`, `e_2 e_1 := -e_3`, and `e_2 e_2 := e_4`. -/
def ZinbielAlgebraZ43.tensor (R : Type*) [CommRing R] : Tensor 4 4 4 R :=
  fun a b c =>
    if a = 0 ∧ b = 1 ∧ c = 2 then 1
    else if a = 0 ∧ b = 2 ∧ c = 3 then 1
    else if a = 1 ∧ b = 0 ∧ c = 2 then -1
    else if a = 1 ∧ b = 1 ∧ c = 3 then 1
    else 0

/-- The Zinbiel algebra `Z⁴₃` over a field `F`: the algebra with basis `e_1, e_2, e_3, e_4`
whose only nonzero products of basis elements are `e_1 e_2 := e_3`, `e_1 e_3 := e_4`,
`e_2 e_1 := -e_3`, and `e_2 e_2 := e_4`. -/
abbrev ZinbielAlgebraZ43 (F : Type*) [Field F] : Type _ :=
  StructAlg F (ZinbielAlgebraZ43.tensor F)

/-- The basis `e_1, e_2, e_3, e_4` of `Z⁴₃`. -/
noncomputable def ZinbielAlgebraZ43.basis (F : Type*) [Field F] :
    Basis (Fin 4) F (ZinbielAlgebraZ43 F) :=
  StructAlg.basis

/-- The multiplication of `Z⁴₃`, the bilinear map `(x, y) ↦ xy`. -/
noncomputable def zinbielZ43Multiplication (F : Type*) [Field F] :
    ZinbielAlgebraZ43 F →ₗ[F] ZinbielAlgebraZ43 F →ₗ[F] ZinbielAlgebraZ43 F :=
  LinearMap.mul F (ZinbielAlgebraZ43 F)

/-- Squaring in `Z⁴₃`, `x ↦ x^2 := xx`: the coordinates of `x^2` in the basis
`e_1, e_2, e_3, e_4` as polynomials in the coordinates of `x`. -/
noncomputable def zinbielZ43Squaring (F : Type*) [Field F] :
    Fin 4 → MvPolynomial (Fin 4) F :=
  diagonalPolynomial (ZinbielAlgebraZ43.basis F) (ZinbielAlgebraZ43.basis F)
    (LinearMap.mul F (ZinbielAlgebraZ43 F))

/-- The commutator of `Z⁴₃`, the bilinear map `(x, y) ↦ [x, y] := xy - yx`. -/
noncomputable def zinbielZ43Commutator (F : Type*) [Field F] :
    ZinbielAlgebraZ43 F →ₗ[F] ZinbielAlgebraZ43 F →ₗ[F] ZinbielAlgebraZ43 F :=
  commutatorMap F (ZinbielAlgebraZ43 F)

/-- The associator of `Z⁴₃`, the trilinear map
`(x, y, z) ↦ (x, y, z) := (xy)z - x(yz)`. -/
noncomputable def zinbielZ43Associator (F : Type*) [Field F] :
    ZinbielAlgebraZ43 F →ₗ[F] ZinbielAlgebraZ43 F →ₗ[F]
      ZinbielAlgebraZ43 F →ₗ[F] ZinbielAlgebraZ43 F :=
  associatorMap F (ZinbielAlgebraZ43 F)

end Catalogue
