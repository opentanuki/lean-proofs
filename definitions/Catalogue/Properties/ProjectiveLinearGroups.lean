import Catalogue.ProjectiveLinearGroups
import Catalogue.Properties.Families.LinearGroups

/-! The properties of the projective linear groups `PGL_n` that the record O000852 asserts.

* `PGL_1` is abelian (`isAbelianAlgGroup`), and `PGL_n` is not abelian over a nonzero
  commutative ring for `n ≥ 2` (`not_isAbelianAlgGroup`).

The claims that `PGL_n` is connected and reductive over a field are not proved here. -/

namespace Catalogue.ProjectiveLinearGroups

open OpenTanuki.AlgebraicGroups Catalogue.Properties Catalogue.Properties.LinearGroups Matrix

universe u v

/-- Let `R` be a commutative ring. Then the projective linear group `PGL_1` over `R`, the
automorphism group of the algebra `M_1`, is abelian. -/
theorem isAbelianAlgGroup (R : Type u) [CommRing R] :
    IsAbelianAlgGroup (ProjectiveLinearGroups.{u, v} 1 R) :=
  isAbelianAlgGroup_of_one (ProjectiveLinearGroups.{u, v} 1 R)

/-- Let `n ≥ 2`, and let `R` be a nonzero commutative ring. Then the projective linear group
`PGL_n` over `R` is not abelian: the conjugations by the elementary matrices `I + E_12` and
`I + E_21` do not commute, since the two products of these matrices do not differ by a scalar
factor. -/
theorem not_isAbelianAlgGroup {n : ℕ} (hn : 2 ≤ n) (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsAbelianAlgGroup (ProjectiveLinearGroups.{u, u} n R) := by
  intro hG
  set i : Fin n := ⟨0, by omega⟩
  set j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  set g : GL (Fin n) R := transvectionGL hij
  set h : GL (Fin n) R := transvectionGL hij.symm
  have hc := (hG R).is_comm.comm (MatrixAlgGroup.toProjectiveLinear R n R g)
    (MatrixAlgGroup.toProjectiveLinear R n R h)
  rw [← map_mul, ← map_mul] at hc
  have hk : (h * g)⁻¹ * (g * h) ∈ (MatrixAlgGroup.toProjectiveLinear.{u, u} R n R).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hc, inv_mul_cancel]
  rw [MatrixAlgGroup.ker_toProjectiveLinear_eq_range_scalar] at hk
  obtain ⟨c, hcu⟩ := hk
  have hgh : g * h = h * g * GeneralLinearGroup.scalar (Fin n) c := by
    rw [hcu, mul_inv_cancel_left]
  have hm := congrArg (fun x : GL (Fin n) R => (x : Matrix (Fin n) (Fin n) R)) hgh
  simp only [Units.val_mul, GeneralLinearGroup.coe_scalar, transvectionGL_val, g, h] at hm
  have e01 := congrFun (congrFun hm i) j
  have e00 := congrFun (congrFun hm i) i
  simp only [Matrix.scalar_apply, Matrix.mul_diagonal] at e01 e00
  rw [transvection_mul_transvection_apply_off hij, transvection_mul_transvection_apply_rev_off hij,
    one_mul] at e01
  rw [transvection_mul_transvection_apply_self hij,
    transvection_mul_transvection_apply_other hij.symm, one_mul, ← e01, ← one_add_one_eq_two,
    add_eq_right] at e00
  exact one_ne_zero e00

end Catalogue.ProjectiveLinearGroups
