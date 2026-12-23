import Catalogue.SpecialLinearLieAlgebras

/-! The Lie algebra `sl_2(F)` and its bracket: O000300 (Lie algebra sl₂) and M001011 (Lie bracket of
sl₂).

The Lie algebra `sl_2(F)` is the special linear Lie algebra `SpecialLinearLieAlgebras 2 F`, with the
basis `E_12`, `E_21`, `H_1` of the off-diagonal matrix units in lexicographic order followed by the
differences `H_i := E_ii - E_{i+1,i+1}`, and its bracket is the commutator of matrices. -/

namespace Catalogue

/-- The Lie algebra `sl_2(F)` of trace-zero `2 × 2` matrices over a field `F`, with the commutator
`[X, Y] := XY - YX` as bracket: `sl_n(F)` with `n = 2`. -/
abbrev Sl2LieAlgebra (F : Type*) [Field F] : Type _ :=
  SpecialLinearLieAlgebras 2 F

/-- The basis `E_12`, `E_21`, `H_1` of `sl_2(F)`. -/
noncomputable def Sl2LieAlgebra.basis (F : Type*) [Field F] :
    Module.Basis (Fin 3) F (Sl2LieAlgebra F) :=
  SpecialLinearLieAlgebras.basis 2 F

/-- The bracket of `sl_2(F)`, the bilinear map `(x, y) ↦ [x, y]`. -/
noncomputable def sl2LieBracket (F : Type*) [Field F] :
    Sl2LieAlgebra F →ₗ[F] Sl2LieAlgebra F →ₗ[F] Sl2LieAlgebra F :=
  specialLinearLieBracket 2 F

/-- The bracket map of `sl_2(F)` is the Lie bracket. -/
theorem sl2LieBracket_apply {F : Type*} [Field F] (x y : Sl2LieAlgebra F) :
    sl2LieBracket F x y = ⁅x, y⁆ :=
  rfl

end Catalogue
