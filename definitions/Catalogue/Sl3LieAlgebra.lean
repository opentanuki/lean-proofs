import Catalogue.SpecialLinearLieAlgebras

/-! The Lie algebra `sl_3(F)` and its bracket: O000301 (Lie algebra sl₃) and M001012 (Lie bracket of
sl₃).

The Lie algebra `sl_3(F)` is the special linear Lie algebra `SpecialLinearLieAlgebras 3 F`, with the
basis `E_12`, `E_13`, `E_21`, `E_23`, `E_31`, `E_32`, `H_1`, `H_2` of the off-diagonal matrix units
in lexicographic order followed by the differences `H_i := E_ii - E_{i+1,i+1}`, and its bracket is
the commutator of matrices. -/

namespace Catalogue

/-- The Lie algebra `sl_3(F)` of trace-zero `3 × 3` matrices over a field `F`, with the commutator
`[X, Y] := XY - YX` as bracket: `sl_n(F)` with `n = 3`. -/
abbrev Sl3LieAlgebra (F : Type*) [Field F] : Type _ :=
  SpecialLinearLieAlgebras 3 F

/-- The basis `E_12`, `E_13`, `E_21`, `E_23`, `E_31`, `E_32`, `H_1`, `H_2` of `sl_3(F)`. -/
noncomputable def Sl3LieAlgebra.basis (F : Type*) [Field F] :
    Module.Basis (Fin 8) F (Sl3LieAlgebra F) :=
  SpecialLinearLieAlgebras.basis 3 F

/-- The bracket of `sl_3(F)`, the bilinear map `(x, y) ↦ [x, y]`. -/
noncomputable def sl3LieBracket (F : Type*) [Field F] :
    Sl3LieAlgebra F →ₗ[F] Sl3LieAlgebra F →ₗ[F] Sl3LieAlgebra F :=
  specialLinearLieBracket 3 F

/-- The bracket map of `sl_3(F)` is the Lie bracket. -/
theorem sl3LieBracket_apply {F : Type*} [Field F] (x y : Sl3LieAlgebra F) :
    sl3LieBracket F x y = ⁅x, y⁆ :=
  rfl

end Catalogue
