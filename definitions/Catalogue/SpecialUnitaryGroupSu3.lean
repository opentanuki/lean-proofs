import OpenTanuki.AlgebraicGroups.Unitary

/-! The special unitary group SU(3): O000862 (Special unitary group SU(3)). Its points are those of
the special unitary group of `3 × 3` complex matrices, realized by the real `6 × 6` matrices
`[[A, -B], [B, A]]`, and its maps are those of the unitary and special unitary groups at `n = 3`. -/

namespace Catalogue

open OpenTanuki OpenTanuki.AlgebraicGroups

universe v

/-- The special unitary group `SU(3)`, the real algebraic group whose points over a commutative
`ℝ`-algebra `S` are the real forms `[[A, -B], [B, A]]` of the complex `3 × 3` matrices `A + iB`
over `S` with `(A - iB)ᵀ(A + iB) = 1` and `det(A + iB) = 1`. -/
noncomputable abbrev SpecialUnitaryGroupSu3 : MatrixAlgGroup.{0, v} ℝ (3 + 3) :=
  MatrixAlgGroup.specialUnitary.{v} 3

end Catalogue
