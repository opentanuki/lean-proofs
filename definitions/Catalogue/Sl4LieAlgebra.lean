import Catalogue.SpecialLinearLieAlgebras

/-! The Lie algebra `sl_4(F)` and its bracket: O000302 (Lie algebra sl₄) and M001013 (Lie bracket of
sl₄).

The Lie algebra `sl_4(F)` is the special linear Lie algebra `SpecialLinearLieAlgebras 4 F`, with the
basis `E_12`, `E_13`, `E_14`, `E_21`, `E_23`, `E_24`, `E_31`, `E_32`, `E_34`, `E_41`, `E_42`,
`E_43`, `H_1`, `H_2`, `H_3` of the off-diagonal matrix units in lexicographic order followed by the
differences `H_i := E_ii - E_{i+1,i+1}`, and its bracket is the commutator of matrices. -/

namespace Catalogue

/-- The Lie algebra `sl_4(F)` of trace-zero `4 × 4` matrices over a field `F`, with the commutator
`[X, Y] := XY - YX` as bracket: `sl_n(F)` with `n = 4`. -/
abbrev Sl4LieAlgebra (F : Type*) [Field F] : Type _ :=
  SpecialLinearLieAlgebras 4 F

/-- The basis `E_12`, `E_13`, `E_14`, `E_21`, `E_23`, `E_24`, `E_31`, `E_32`, `E_34`, `E_41`,
`E_42`, `E_43`, `H_1`, `H_2`, `H_3` of `sl_4(F)`. -/
noncomputable def Sl4LieAlgebra.basis (F : Type*) [Field F] :
    Module.Basis (Fin 15) F (Sl4LieAlgebra F) :=
  SpecialLinearLieAlgebras.basis 4 F

/-- The bracket of `sl_4(F)`, the bilinear map `(x, y) ↦ [x, y]`. -/
noncomputable def sl4LieBracket (F : Type*) [Field F] :
    Sl4LieAlgebra F →ₗ[F] Sl4LieAlgebra F →ₗ[F] Sl4LieAlgebra F :=
  specialLinearLieBracket 4 F

/-- The bracket map of `sl_4(F)` is the Lie bracket. -/
theorem sl4LieBracket_apply {F : Type*} [Field F] (x y : Sl4LieAlgebra F) :
    sl4LieBracket F x y = ⁅x, y⁆ :=
  rfl

end Catalogue
