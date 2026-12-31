import Catalogue.Properties.FischerGroupFi24Relations

/-! The properties of `Fi_24'` that the record O000542 asserts.

* `Fi_24'` is perfect (`isPerfectGroup`): its standard generators satisfy `a^2 = 1`, `b^3 = 1`, and
  `(ab)^{29} = 1`, whose exponent sums `(2, 0)`, `(0, 3)`, and `(29, 29)` span `ℤ²`, so their images
  in the abelianization are trivial.
* `Fi_24'` is not abelian (`not_isCommutative`), since its standard generators do not commute, hence
  not cyclic (`not_isCyclicGroup`); being perfect and nontrivial, it is not solvable
  (`not_isSolvableGroup`), hence not nilpotent (`not_isNilpotentGroup`). -/

namespace Catalogue.Properties.FischerGroupFi24

open Catalogue.Properties Catalogue.Properties.UnprovedSimpleGroups GenWord
open Catalogue.FischerGroupFi24 (a b)
open Catalogue.Properties.FischerGroupFi24Relations (a_sq b_cube ab_pow_29 mul_ne)

/-- The words `a^2`, `b^3`, `(ab)^{29}` in the standard generators. -/
def relations : List (GenWord 2) :=
  [pow (gen 0) 2, pow (gen 1) 3, pow (mul (gen 0) (gen 1)) 29]

/-- The standard generators of `Fi_24'` satisfy `a^2 = 1`, `b^3 = 1`, `(ab)^{29} = 1`. -/
theorem relations_eval : ∀ r ∈ relations, r.eval ![a, b] = 1 := by
  intro r hr
  simp only [relations, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact a_sq
  · exact b_cube
  · exact ab_pow_29

/-- Integer combinations of the exponent sums of the relations give `(1, 0)` and `(0, 1)`. -/
theorem relations_span : SpansUnitVectors relations ![[-43, -29, 3], [-29, -19, 2]] := by
  decide

/-- The standard generator `a` is invertible, since `a^2 = 1`. -/
theorem isUnit_a : IsUnit a :=
  IsUnit.of_pow_eq_one a_sq two_ne_zero

/-- The standard generator `b` is invertible, since `b^3 = 1`. -/
theorem isUnit_b : IsUnit b :=
  IsUnit.of_pow_eq_one b_cube (by decide)

/-- The group `Fi_24'` is perfect. -/
theorem isPerfectGroup : IsPerfectGroup Catalogue.FischerGroupFi24 :=
  isPerfectGroup_generatedBy_of_relations isUnit_a isUnit_b relations relations_eval _
    relations_span

/-- The group `Fi_24'` is not abelian, since its standard generators do not commute. -/
theorem not_isCommutative : ¬ IsCommutative Catalogue.FischerGroupFi24 :=
  not_isCommutative_generatedBy isUnit_a isUnit_b mul_ne

/-- The group `Fi_24'` is not cyclic. -/
theorem not_isCyclicGroup : ¬ IsCyclicGroup Catalogue.FischerGroupFi24 :=
  SimpleGroups.not_isCyclicGroup_of_not_isCommutative not_isCommutative

/-- The group `Fi_24'` is not solvable, since it is perfect and nontrivial. -/
theorem not_isSolvableGroup : ¬ IsSolvableGroup Catalogue.FischerGroupFi24 :=
  not_isSolvableGroup_generatedBy isUnit_a isUnit_b mul_ne isPerfectGroup

/-- The group `Fi_24'` is not nilpotent, since it is not solvable. -/
theorem not_isNilpotentGroup : ¬ IsNilpotentGroup Catalogue.FischerGroupFi24 :=
  SimpleGroups.not_isNilpotentGroup_of_not_isSolvableGroup not_isSolvableGroup

end Catalogue.Properties.FischerGroupFi24
