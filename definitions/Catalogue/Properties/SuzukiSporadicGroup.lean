import Catalogue.SuzukiSporadicGroup
import Catalogue.Properties.Support.UnprovedSimpleGroups

/-! The properties of `Suz` that the record O000532 asserts.

* `Suz` is perfect (`isPerfectGroup`): its standard generators satisfy relations whose exponent
  sums span `ℤ²`, checked by evaluating the words on the matrices, so their images in the
  abelianization are trivial.
* `Suz` is not abelian (`not_isCommutative`), since its standard generators do not commute, hence
  not cyclic (`not_isCyclicGroup`); being perfect and nontrivial, it is not solvable
  (`not_isSolvableGroup`), hence not nilpotent (`not_isNilpotentGroup`). -/

namespace Catalogue.SuzukiSporadicGroup

open Catalogue.Properties Catalogue.Properties.UnprovedSimpleGroups GenWord

/-! ### Relations of the standard generators

The perfectness of the group follows from the relations `a^2 = 1`, `b^{3} = 1`, `(ab)^{13} = 1` of its standard
generators, checked by evaluating the words on the matrices, since integer combinations of their
exponent sums give `(1, 0)` and `(0, 1)`. -/

/-- The representation of the `64 × 64` matrices over `𝔽_3` used to check relations: lists of rows in base 3, multiplied row by row with the sums of products held in base 512. -/
abbrev rep : MatRep (Matrix (Fin 64) (Fin 64) (ZMod 3)) (List ℕ) :=
  RowMat.rep 3 512 64 (by decide) (by decide)

/-- The standard generators `a` and `b` in the representation `rep`. -/
def gens : Fin 2 → List ℕ := ![aRows, bRows]

/-- The representation `gens` represents the standard generators. -/
theorem toMat_gens : rep.toMat ∘ gens = ![a, b] := by
  funext i
  fin_cases i
  · exact rfl
  · exact rfl

/-- The words `a^2`, `b^{3}`, `(ab)^{13}` in the standard generators. -/
def relations : List (GenWord 2) :=
  [pow (gen 0) 2,
    pow (gen 1) 3,
    pow (mul (gen 0) (gen 1)) 13]

/-- The relation `a^2 = 1` holds in the representation `rep`. -/
theorem check_0 : rep.evalWord gens (pow (gen 0) 2) = rep.one := by
  decide +kernel

/-- The relation `b^{3} = 1` holds in the representation `rep`. -/
theorem check_1 : rep.evalWord gens (pow (gen 1) 3) = rep.one := by
  decide +kernel

/-- The relation `(ab)^{13} = 1` holds in the representation `rep`. -/
theorem check_2 : rep.evalWord gens (pow (mul (gen 0) (gen 1)) 13) = rep.one := by
  decide +kernel


/-- The standard generators satisfy `a^2 = 1`, `b^{3} = 1`, `(ab)^{13} = 1`. -/
theorem relations_eval : ∀ r ∈ relations, r.eval ![a, b] = 1 := by
  rw [← toMat_gens]
  intro r hr
  simp only [relations, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  exacts [rep.eval_eq_one gens _ check_0, rep.eval_eq_one gens _ check_1, rep.eval_eq_one gens _ check_2]

/-- Integer combinations of the exponent sums of the relations give `(1, 0)` and `(0, 1)`. -/
theorem relations_span : SpansUnitVectors relations ![[-175, -117, 27], [13, 9, -2]] := by
  decide

/-- The standard generator `a` is invertible, since `a^2 = 1`. -/
theorem isUnit_a : IsUnit a :=
  IsUnit.of_pow_eq_one (show a ^ 2 = 1 from relations_eval (pow (gen 0) 2) List.mem_cons_self)
    two_ne_zero

/-- The standard generator `b` is invertible, since `b^{3} = 1`. -/
theorem isUnit_b : IsUnit b :=
  IsUnit.of_pow_eq_one (show b ^ 3 = 1 from
    relations_eval (pow (gen 1) 3) (List.mem_cons_of_mem _ List.mem_cons_self)) (by decide)

/-- The standard generators do not commute: the entries `(0, 0)` of `ab` and `ba` differ. -/
theorem mul_ne : a * b ≠ b * a := by
  have h : rep.toMat (gens 0) * rep.toMat (gens 1) ≠ rep.toMat (gens 1) * rep.toMat (gens 0) :=
    RowMat.mul_ne_of_digit (q := 3) (W := 512) (by decide) (by decide) ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide +kernel)
  have h0 : rep.toMat (gens 0) = a := congrFun toMat_gens 0
  have h1 : rep.toMat (gens 1) = b := congrFun toMat_gens 1
  rwa [h0, h1] at h

/-- The group `Suz` is perfect. -/
theorem isPerfectGroup : IsPerfectGroup SuzukiSporadicGroup :=
  isPerfectGroup_generatedBy_of_relations isUnit_a isUnit_b relations relations_eval _
    relations_span

/-- The group `Suz` is not abelian, since its standard generators do not commute. -/
theorem not_isCommutative : ¬ IsCommutative SuzukiSporadicGroup :=
  not_isCommutative_generatedBy isUnit_a isUnit_b mul_ne

/-- The group `Suz` is not cyclic. -/
theorem not_isCyclicGroup : ¬ IsCyclicGroup SuzukiSporadicGroup :=
  SimpleGroups.not_isCyclicGroup_of_not_isCommutative not_isCommutative

/-- The group `Suz` is not solvable, since it is perfect and nontrivial. -/
theorem not_isSolvableGroup : ¬ IsSolvableGroup SuzukiSporadicGroup :=
  not_isSolvableGroup_generatedBy isUnit_a isUnit_b mul_ne isPerfectGroup

/-- The group `Suz` is not nilpotent, since it is not solvable. -/
theorem not_isNilpotentGroup : ¬ IsNilpotentGroup SuzukiSporadicGroup :=
  SimpleGroups.not_isNilpotentGroup_of_not_isSolvableGroup not_isSolvableGroup

end Catalogue.SuzukiSporadicGroup
