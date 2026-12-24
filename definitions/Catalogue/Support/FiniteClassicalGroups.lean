import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Data.Matrix.Mul

/-! The isometry group of a quadratic form, used by the records of the finite orthogonal groups
O000734, O000735, and O000736. -/

namespace Catalogue.FiniteClassicalGroups

open Matrix

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]

/-- The isometry group of a function `Q : (ι → K) → K`: the invertible matrices `g` with
`Q (g v) = Q v` for every vector `v`, which for a quadratic form `Q` is its orthogonal group. -/
def isometryGroup (Q : (ι → K) → K) : Subgroup (GL ι K) where
  carrier := {g | ∀ v, Q (g.val *ᵥ v) = Q v}
  one_mem' := fun v => by simp
  mul_mem' := fun {g h} hg hh v => by
    simp only [Set.mem_ofPred_eq, Units.val_mul, ← Matrix.mulVec_mulVec] at hg hh ⊢
    rw [hg, hh]
  inv_mem' := fun {g} hg v => by
    simp only [Set.mem_ofPred_eq] at hg ⊢
    have := hg ((g⁻¹).val *ᵥ v)
    rwa [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec,
      eq_comm] at this

end Catalogue.FiniteClassicalGroups
