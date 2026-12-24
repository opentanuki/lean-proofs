import Catalogue.SpecialUnitaryGroupSu2
import Catalogue.Properties.SpecialUnitaryGroups
import OpenTanuki.AlgebraicGroups.UnitaryLie

/-! The properties of the special unitary group `SU(2)` that the record O000861 asserts, and the
Lie algebra relationship of the record O000322. The group `SU(2)` is the real algebraic group
`SpecialUnitaryGroupSu2` of degree `2 + 2` whose points over a commutative `ℝ`-algebra `S` are the
real forms `[[a + bi, -(c + di)], [c - di, a - bi]]` of the unit quaternions `a + bi + cj + dk`
over `S`.

* `SU(2)` is not abelian (`not_isAbelianAlgGroup`): the unit quaternions `i` and `j` do not
  commute.
* `SU(2)` is compact (`isCompactAlgGroup`).
* The Lie algebra of `SU(2)` is `su(2)` (`nonempty_lieAlgebraEquiv`).
* `SU(2)` is reductive (`isReductiveAlgGroup`), as the special unitary group `SU(n)` for
  `n = 2`.

The record's claim that `SU(2)` is connected is not proved here. -/

namespace Catalogue.SpecialUnitaryGroupSu2

open OpenTanuki OpenTanuki.AlgebraicGroups Catalogue.Properties Matrix Quaternion

/-- The quaternion `i`. -/
def quaternionI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

/-- The quaternion `j`. -/
def quaternionJ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

theorem quaternionI_mem : quaternionI ∈ _root_.unitary ℍ[ℝ] :=
  Unitary.mem_iff.mpr ⟨by ext <;> simp [quaternionI], by ext <;> simp [quaternionI]⟩

theorem quaternionJ_mem : quaternionJ ∈ _root_.unitary ℍ[ℝ] :=
  Unitary.mem_iff.mpr ⟨by ext <;> simp [quaternionJ], by ext <;> simp [quaternionJ]⟩

/-- Let `q` be a unit quaternion. Then the real form `quaternionSU2Matrix q` is a real point of
`SU(2)`. -/
theorem quaternionSU2Unit_mem (q : ℍ[ℝ]) (hq : q ∈ _root_.unitary ℍ[ℝ]) :
    quaternionSU2Unit q hq ∈ (SpecialUnitaryGroupSu2.{0}).points ℝ :=
  (MatrixAlgGroup.mem_points_specialUnitary_two_iff ℝ _).mpr
    ⟨by rw [quaternionSU2Unit_val, MatrixAlgGroup.su2Quaternion_su2Matrix],
      by rw [quaternionSU2Unit_val, MatrixAlgGroup.su2Quaternion_su2Matrix]; exact hq⟩

/-- The special unitary group `SU(2)`, as a real algebraic group, is not abelian: the real points
of the unit quaternions `i` and `j` do not commute, since `ij = k` and `ji = -k`. -/
theorem not_isAbelianAlgGroup : ¬ IsAbelianAlgGroup (SpecialUnitaryGroupSu2.{0}) := by
  refine not_isAbelianAlgGroup_of_mem (S := ℝ) (quaternionSU2Unit_mem _ quaternionI_mem)
    (quaternionSU2Unit_mem _ quaternionJ_mem) fun h => ?_
  have h1 := congrArg (fun g : GL (Fin (2 + 2)) ℝ =>
    MatrixAlgGroup.su2Quaternion ℝ (g : Matrix (Fin (2 + 2)) (Fin (2 + 2)) ℝ)) h
  simp only [Units.val_mul, quaternionSU2Unit_val, ← MatrixAlgGroup.quaternionSU2Matrix_mul,
    MatrixAlgGroup.su2Quaternion_su2Matrix] at h1
  have h2 := congrArg QuaternionAlgebra.imK h1
  simp [quaternionI, quaternionJ] at h2
  norm_num at h2

/-- The special unitary group `SU(2)`, as a real algebraic group, is compact: its real points are
real orthogonal `4 × 4` matrices. -/
theorem isCompactAlgGroup : IsCompactAlgGroup (SpecialUnitaryGroupSu2.{0}) :=
  SpecialUnitaryGroups.isCompactAlgGroup 2

/-- The Lie algebra of the special unitary group `SU(2)`, the real matrices `X` with
`1 + εX ∈ SU(2)(ℝ[ε])`, is isomorphic to the Lie algebra `su(2)` over `ℝ`. -/
theorem nonempty_lieAlgebraEquiv :
    Nonempty ((SpecialUnitaryGroupSu2.{0}).lieAlgebra ℝ ≃ₗ⁅ℝ⁆ Su2LieAlgebra ℝ) :=
  ⟨MatrixAlgGroup.lieAlgebraEquiv_specialUnitary_two⟩

/-- The special unitary group `SU(2)`, a real algebraic group, is reductive, since it is the
special unitary group `SU(n)` for `n = 2`. -/
theorem isReductiveAlgGroup : IsReductiveAlgGroup (SpecialUnitaryGroupSu2.{0}) :=
  SpecialUnitaryGroups.isReductiveAlgGroup 2

end Catalogue.SpecialUnitaryGroupSu2
