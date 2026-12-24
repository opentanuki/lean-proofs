import Catalogue.KaplanskyJordanSuperalgebraK3
import Catalogue.Properties.Support.Nonassociative

/-! Basic properties of the Kaplansky Jordan superalgebra `K_3` (record O000235), over every field
`F` in which `2` is invertible, for the product of the record taken as an ordinary product.

* `K_3` is not unital (`not_isUnital`): an identity `u` would satisfy `ue = e`, which forces
  `u = e`, while `ez = z/2 ≠ z`.
* `K_3` is not commutative (`not_isCommutative`), since `zw = e` and `wz = -e`.
* `K_3` is not associative (`not_isAssociative`), since `(zw)z = ez = z/2` while
  `z(wz) = -ze = -z/2`. -/

namespace Catalogue.KaplanskyJordanSuperalgebraK3

open Properties Nonassoc

/-- For every field `F` in which `2` is invertible, `K_3` is not unital. -/
theorem not_isUnital (F : Type*) [Field F] [Invertible (2 : F)] :
    ¬Properties.IsUnital (KaplanskyJordanSuperalgebraK3 F) := by
  rintro ⟨⟨u, hu⟩⟩
  -- the coordinate of `e` in `ue = e` and the coordinate of `z` in `uz = z`
  have he := congrArg (fun v : KaplanskyJordanSuperalgebraK3 F => v 0) (hu (StructAlg.basis 0)).1
  have hz := congrArg (fun v : KaplanskyJordanSuperalgebraK3 F => v 1) (hu (StructAlg.basis 1)).1
  simp only [mul_basis_apply, StructAlg.basis_apply, Fin.sum_univ_three] at he hz
  simp [tensor] at he hz
  rw [he, mul_one] at hz
  have h := mul_inv_cancel₀ (Invertible.ne_zero (2 : F))
  rw [hz] at h
  exact one_ne_zero (α := F) (by linear_combination h)

/-- For every field `F` in which `2` is invertible, `K_3` is not commutative: `zw = e`, while
`wz = -e`. -/
theorem not_isCommutative (F : Type*) [Field F] [Invertible (2 : F)] :
    ¬IsCommutative (KaplanskyJordanSuperalgebraK3 F) := by
  refine not_isCommutative_of_tensor 1 2 0 fun h => Invertible.ne_zero (2 : F) ?_
  simp [tensor] at h
  linear_combination h

/-- For every field `F` in which `2` is invertible, `K_3` is not associative: `(zw)z = z/2`, while
`z(wz) = -z/2`. -/
theorem not_isAssociative (F : Type*) [Field F] [Invertible (2 : F)] :
    ¬IsAssociative (KaplanskyJordanSuperalgebraK3 F) := by
  refine not_isAssociative_of_tensor 1 2 1 1 fun h => one_ne_zero (α := F) ?_
  simp [tensor] at h
  rw [← inv_two_add_inv_two F]
  linear_combination h

end Catalogue.KaplanskyJordanSuperalgebraK3
