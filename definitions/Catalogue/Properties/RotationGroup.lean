import Catalogue.RotationGroup
import Catalogue.So3LieAlgebra
import Catalogue.Properties.SpecialOrthogonalGroups
import Catalogue.Properties.Support.UnprovedFoundations

/-! The properties of the rotation group `SO(3)` that the record O000855 asserts, and the
identification of its Lie algebra with the record O000321. The group is `SO_n` for `n = 3`, so
the first two follow from the theorems on the special orthogonal groups.

* `SO(3)` is not abelian over a nonzero commutative ring (`not_isAbelianAlgGroup`).
* `SO(3)` over `ℝ` is compact (`isCompactAlgGroup`).
* The Lie algebra of `SO(3)` over a commutative ring in which `2` is not a zero divisor is
  `so(3)` (`nonempty_lieAlgebraEquiv`).
* `SO(3)` over a field of characteristic other than `2` is reductive (`isReductiveAlgGroup`), as
  the special orthogonal group `SO_3`.

The claim that `SO(3)` is connected over a field of characteristic other than `2` is not proved
here. -/

namespace Catalogue.RotationGroup

open OpenTanuki.AlgebraicGroups Catalogue.Properties

universe u

/-- Let `R` be a nonzero commutative ring. Then the rotation group `SO(3)` over `R` is not
abelian. -/
theorem not_isAbelianAlgGroup (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsAbelianAlgGroup (RotationGroup.{u, u} R) :=
  SpecialOrthogonalGroups.not_isAbelianAlgGroup le_rfl R

/-- The rotation group `SO(3)` over `ℝ` is compact. -/
theorem isCompactAlgGroup : IsCompactAlgGroup (RotationGroup.{0, 0} ℝ) :=
  SpecialOrthogonalGroups.isCompactAlgGroup 3

/-- Let `R` be a commutative ring in which `2` is not a zero divisor. Then the Lie algebra of the
rotation group `SO(3)` over `R` is isomorphic to the Lie algebra `so(3)` over `R`. -/
theorem nonempty_lieAlgebraEquiv (R : Type u) [CommRing R] (h2 : IsLeftRegular (2 : R)) :
    Nonempty ((RotationGroup.{u, u} R).lieAlgebra R ≃ₗ⁅R⁆ So3LieAlgebra R) :=
  ⟨MatrixAlgGroup.lieAlgebraEquiv_specialOrthogonal_three R h2⟩

/-- Let `F` be a field of characteristic other than `2`. Then the rotation group `SO(3)` over `F`
is reductive, since it is the special orthogonal group `SO_3`. -/
theorem isReductiveAlgGroup (F : Type u) [Field F] (h2 : (2 : F) ≠ 0) :
    IsReductiveAlgGroup (RotationGroup.{u, u} F) :=
  SpecialOrthogonalGroups.isReductiveAlgGroup 3 F h2

end Catalogue.RotationGroup
