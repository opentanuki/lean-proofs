import Catalogue.FischerGroupFi23
import Catalogue.Properties.Support.UnprovedSimpleGroups

/-! The properties of `Fi_{23}` that the record O000541 asserts.

* `Fi_{23}` is perfect (`isPerfectGroup`): its standard generators satisfy relations whose exponent
  sums span `ℤ²`, checked by evaluating the words on the matrices, so their images in the
  abelianization are trivial.
* `Fi_{23}` is not abelian (`not_isCommutative`), since its standard generators do not commute, hence
  not cyclic (`not_isCyclicGroup`); being perfect and nontrivial, it is not solvable
  (`not_isSolvableGroup`), hence not nilpotent (`not_isNilpotentGroup`). -/

namespace Catalogue.FischerGroupFi23

open Catalogue.Properties Catalogue.Properties.UnprovedSimpleGroups GenWord

/-! ### Relations of the standard generators

The perfectness of the group follows from the relations `a^2 = 1`, `b^{3} = 1`, `(ababababababab^{2})^{13} = 1` of its standard
generators, checked by evaluating the words on the matrices, since integer combinations of their
exponent sums give `(1, 0)` and `(0, 1)`. -/

/-- The representation of the `782 × 782` matrices over `𝔽_2` used to check relations: numbers whose bit `782 i + j` is the entry `(i, j)`, multiplied with bitwise operations on whole matrices. -/
abbrev rep : MatRep (Matrix (Fin 782) (Fin 782) (ZMod 2)) (ℕ) :=
  F2Mat.rep 782 (by decide)

/-- The standard generators `a` and `b` in the representation `rep`. -/
def gens : Fin 2 → ℕ := ![F2Mat.enc 782 aRows, F2Mat.enc 782 bRows]

/-- The representation `gens` represents the standard generators. -/
theorem toMat_gens : rep.toMat ∘ gens = ![a, b] := by
  funext i
  fin_cases i
  · exact F2Mat.toMat_enc 782 aRows (by decide +kernel)
  · exact F2Mat.toMat_enc 782 bRows (by decide +kernel)

/-- The words `a^2`, `b^{3}`, `(ababababababab^{2})^{13}` in the standard generators. -/
def relations : List (GenWord 2) :=
  [pow (gen 0) 2,
    pow (gen 1) 3,
    pow (mul (pow (mul (gen 0) (gen 1)) 6) (mul (gen 0) (pow (gen 1) 2))) 13]

/-- The relation `a^2 = 1` holds in the representation `rep`. -/
theorem check_0 : rep.evalWord gens (pow (gen 0) 2) = rep.one := by
  decide +kernel

/-- The relation `b^{3} = 1` holds in the representation `rep`. -/
theorem check_1 : rep.evalWord gens (pow (gen 1) 3) = rep.one := by
  decide +kernel

/-- The relation `(ababababababab^{2})^{13} = 1` holds in the representation `rep`. -/
theorem check_2 : rep.evalWord gens (pow (mul (pow (mul (gen 0) (gen 1)) 6) (mul (gen 0) (pow (gen 1) 2))) 13) = rep.one := by
  decide +kernel


/-- The standard generators satisfy `a^2 = 1`, `b^{3} = 1`, `(ababababababab^{2})^{13} = 1`. -/
theorem relations_eval : ∀ r ∈ relations, r.eval ![a, b] = 1 := by
  rw [← toMat_gens]
  intro r hr
  simp only [relations, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  exacts [rep.eval_eq_one gens _ check_0, rep.eval_eq_one gens _ check_1, rep.eval_eq_one gens _ check_2]

/-- Integer combinations of the exponent sums of the relations give `(1, 0)` and `(0, 1)`. -/
theorem relations_span : SpansUnitVectors relations ![[9419, 7176, -207], [-91, -69, 2]] := by
  decide

/-- The standard generator `a` is invertible, since `a^2 = 1`. -/
theorem isUnit_a : IsUnit a :=
  IsUnit.of_pow_eq_one (show a ^ 2 = 1 from relations_eval (pow (gen 0) 2) List.mem_cons_self)
    two_ne_zero

/-- The standard generator `b` is invertible, since `b^{3} = 1`. -/
theorem isUnit_b : IsUnit b :=
  IsUnit.of_pow_eq_one (show b ^ 3 = 1 from
    relations_eval (pow (gen 1) 3) (List.mem_cons_of_mem _ List.mem_cons_self)) (by decide)

/-- The standard generators do not commute: the entries `(0, 1)` of `ab` and `ba` differ. -/
theorem mul_ne : a * b ≠ b * a := by
  have h : rep.toMat (gens 0) * rep.toMat (gens 1) ≠ rep.toMat (gens 1) * rep.toMat (gens 0) :=
    F2Mat.mul_ne_of_testBit (d := 782) (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide +kernel)
  have h0 : rep.toMat (gens 0) = a := congrFun toMat_gens 0
  have h1 : rep.toMat (gens 1) = b := congrFun toMat_gens 1
  rwa [h0, h1] at h

/-- The group `Fi_{23}` is perfect. -/
theorem isPerfectGroup : IsPerfectGroup FischerGroupFi23 :=
  isPerfectGroup_generatedBy_of_relations isUnit_a isUnit_b relations relations_eval _
    relations_span

/-- The group `Fi_{23}` is not abelian, since its standard generators do not commute. -/
theorem not_isCommutative : ¬ IsCommutative FischerGroupFi23 :=
  not_isCommutative_generatedBy isUnit_a isUnit_b mul_ne

/-- The group `Fi_{23}` is not cyclic. -/
theorem not_isCyclicGroup : ¬ IsCyclicGroup FischerGroupFi23 :=
  SimpleGroups.not_isCyclicGroup_of_not_isCommutative not_isCommutative

/-- The group `Fi_{23}` is not solvable, since it is perfect and nontrivial. -/
theorem not_isSolvableGroup : ¬ IsSolvableGroup FischerGroupFi23 :=
  not_isSolvableGroup_generatedBy isUnit_a isUnit_b mul_ne isPerfectGroup

/-- The group `Fi_{23}` is not nilpotent, since it is not solvable. -/
theorem not_isNilpotentGroup : ¬ IsNilpotentGroup FischerGroupFi23 :=
  SimpleGroups.not_isNilpotentGroup_of_not_isSolvableGroup not_isSolvableGroup

end Catalogue.FischerGroupFi23
