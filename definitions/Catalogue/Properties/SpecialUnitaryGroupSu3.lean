import Catalogue.SpecialUnitaryGroupSu3
import Catalogue.Properties.SpecialUnitaryGroups
import OpenTanuki.AlgebraicGroups.UnitaryLie

/-! The properties of the special unitary group `SU(3)` that the record O000862 asserts, and the
Lie algebra relationship of the record O000323. The group `SU(3)` is the real algebraic group
`SpecialUnitaryGroupSu3`, the special unitary group `SU(n)` of `SpecialUnitaryGroups` for `n = 3`.

* `SU(3)` is not abelian (`not_isAbelianAlgGroup`): the real forms of `diag(i, -i, 1)` and of the
  matrix that maps `e₁ ↦ e₂`, `e₂ ↦ -e₁`, and `e₃ ↦ e₃` do not commute.
* `SU(3)` is compact (`isCompactAlgGroup`).
* The Lie algebra of `SU(3)` is `su(3)` (`nonempty_lieAlgebraEquiv`).
* `SU(3)` is reductive (`isReductiveAlgGroup`), as the special unitary group `SU(n)` for
  `n = 3`.

The record's claim that `SU(3)` is connected is not proved here. -/

namespace Catalogue.SpecialUnitaryGroupSu3

open OpenTanuki OpenTanuki.AlgebraicGroups Catalogue.Properties

/-- The special unitary group `SU(3)`, as a real algebraic group, is not abelian: the real forms of
the complex special unitary matrices `diag(i, -i, 1)` and of the matrix that maps `e₁ ↦ e₂`,
`e₂ ↦ -e₁`, and `e₃ ↦ e₃` are real points that do not commute. -/
theorem not_isAbelianAlgGroup : ¬ IsAbelianAlgGroup (SpecialUnitaryGroupSu3.{0}) :=
  SpecialUnitaryGroups.not_isAbelianAlgGroup (n := 3) (by norm_num)

/-- The special unitary group `SU(3)`, as a real algebraic group, is compact: its real points are
real orthogonal `6 × 6` matrices. -/
theorem isCompactAlgGroup : IsCompactAlgGroup (SpecialUnitaryGroupSu3.{0}) :=
  SpecialUnitaryGroups.isCompactAlgGroup 3

/-- The Lie algebra of the special unitary group `SU(3)`, the real matrices `X` with
`1 + εX ∈ SU(3)(ℝ[ε])`, is isomorphic to the Lie algebra `su(3)`. -/
theorem nonempty_lieAlgebraEquiv :
    Nonempty ((SpecialUnitaryGroupSu3.{0}).lieAlgebra ℝ ≃ₗ⁅ℝ⁆ Su3LieAlgebra) :=
  ⟨MatrixAlgGroup.lieAlgebraEquiv_specialUnitary_three⟩

/-- The special unitary group `SU(3)`, a real algebraic group, is reductive, since it is the
special unitary group `SU(n)` for `n = 3`. -/
theorem isReductiveAlgGroup : IsReductiveAlgGroup (SpecialUnitaryGroupSu3.{0}) :=
  SpecialUnitaryGroups.isReductiveAlgGroup 3

end Catalogue.SpecialUnitaryGroupSu3
