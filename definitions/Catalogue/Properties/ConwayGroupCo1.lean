import Catalogue.ConwayGroupCo1
import Catalogue.Properties.Support.SimpleGroupsMatrices
import Catalogue.Properties.Support.UnprovedSimpleGroups

/-! The properties of `Co_1` that the record O000536 asserts.

* `Co_1` is not abelian (`not_isCommutative`), since its standard generators do not commute, and
  hence not cyclic (`not_isCyclicGroup`).
* `Co_1` is perfect (`isPerfectGroup`): its standard generators satisfy relations whose exponent
  sums span `ℤ²`, checked by evaluating the words on the matrices, so their images in the
  abelianization are trivial. Being perfect and nontrivial, it is not solvable
  (`not_isSolvableGroup`), hence not nilpotent (`not_isNilpotentGroup`). -/

namespace Catalogue.ConwayGroupCo1

open Catalogue.Properties Catalogue.SimpleGroupsMatrices
open Catalogue.Properties.UnprovedSimpleGroups GenWord

set_option maxRecDepth 100000 in
/-- The rows of the inverse `b^{2}` of the standard generator `b`, which has order 3, encoded
as in `bRows`. -/
def bInvRows : List ℕ :=
  [12782235,
   14051977,
   6509579,
   10791335,
   736877,
   14243026,
   2237074,
   1617976,
   4973111,
   4356336,
   15836545,
   14752854,
   11160856,
   2868952,
   5899757,
   104121,
   16234256,
   6104291,
   3299756,
   16120864,
   15244249,
   529699,
   10922617,
   7083235]

/-- The inverse of the standard generator `b`. -/
def bInv : Matrix (Fin 24) (Fin 24) (ZMod 2) := matrixOfRows 2 24 bInvRows

/-- The group `Co_1` is not abelian: its standard generator `a` is an involution, `b` is
invertible, and the entries of `ab` and `ba` in row 0 and column 1 differ. -/
theorem not_isCommutative : ¬ IsCommutative ConwayGroupCo1 :=
  Properties.SimpleGroupsMatrices.not_isCommutative_generatedBy (b' := bInv) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) 0 1 (by decide +kernel)

/-- The group `Co_1` is not cyclic. -/
theorem not_isCyclicGroup : ¬ IsCyclicGroup ConwayGroupCo1 :=
  SimpleGroups.not_isCyclicGroup_of_not_isCommutative not_isCommutative

/-! ### Relations of the standard generators

The perfectness of the group follows from the relations `a^2 = 1`, `b^{3} = 1`, `(ab)^{40} = 1`, `(abababab^{2}abab^{2}ab^{2})^{33} = 1` of its standard
generators, checked by evaluating the words on the matrices, since integer combinations of their
exponent sums give `(1, 0)` and `(0, 1)`. -/

/-- The representation of the `24 × 24` matrices over `𝔽_2` used to check relations: numbers whose bit `24 i + j` is the entry `(i, j)`, multiplied with bitwise operations on whole matrices. -/
abbrev rep : MatRep (Matrix (Fin 24) (Fin 24) (ZMod 2)) (ℕ) :=
  F2Mat.rep 24 (by decide)

/-- The standard generators `a` and `b` in the representation `rep`. -/
def gens : Fin 2 → ℕ := ![F2Mat.enc 24 aRows, F2Mat.enc 24 bRows]

/-- The representation `gens` represents the standard generators. -/
theorem toMat_gens : rep.toMat ∘ gens = ![a, b] := by
  funext i
  fin_cases i
  · exact F2Mat.toMat_enc 24 aRows (by decide +kernel)
  · exact F2Mat.toMat_enc 24 bRows (by decide +kernel)

/-- The words `a^2`, `b^{3}`, `(ab)^{40}`, `(abababab^{2}abab^{2}ab^{2})^{33}` in the standard generators. -/
def relations : List (GenWord 2) :=
  [pow (gen 0) 2,
    pow (gen 1) 3,
    pow (mul (gen 0) (gen 1)) 40,
    pow (mul (mul (mul (pow (mul (gen 0) (gen 1)) 3) (mul (gen 0) (pow (gen 1) 2))) (mul (gen 0) (gen 1))) (pow (mul (gen 0) (pow (gen 1) 2)) 2)) 33]

/-- The relation `a^2 = 1` holds in the representation `rep`. -/
theorem check_0 : rep.evalWord gens (pow (gen 0) 2) = rep.one := by
  decide +kernel

/-- The relation `b^{3} = 1` holds in the representation `rep`. -/
theorem check_1 : rep.evalWord gens (pow (gen 1) 3) = rep.one := by
  decide +kernel

/-- The relation `(ab)^{40} = 1` holds in the representation `rep`. -/
theorem check_2 : rep.evalWord gens (pow (mul (gen 0) (gen 1)) 40) = rep.one := by
  decide +kernel

/-- The relation `(abababab^{2}abab^{2}ab^{2})^{33} = 1` holds in the representation `rep`. -/
theorem check_3 : rep.evalWord gens (pow (mul (mul (mul (pow (mul (gen 0) (gen 1)) 3) (mul (gen 0) (pow (gen 1) 2))) (mul (gen 0) (gen 1))) (pow (mul (gen 0) (pow (gen 1) 2)) 2)) 33) = rep.one := by
  decide +kernel


/-- The standard generators satisfy `a^2 = 1`, `b^{3} = 1`, `(ab)^{40} = 1`, `(abababab^{2}abab^{2}ab^{2})^{33} = 1`. -/
theorem relations_eval : ∀ r ∈ relations, r.eval ![a, b] = 1 := by
  rw [← toMat_gens]
  intro r hr
  simp only [relations, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  exacts [rep.eval_eq_one gens _ check_0, rep.eval_eq_one gens _ check_1, rep.eval_eq_one gens _ check_2, rep.eval_eq_one gens _ check_3]

/-- Integer combinations of the exponent sums of the relations give `(1, 0)` and `(0, 1)`. -/
theorem relations_span : SpansUnitVectors relations ![[6485, 4290, -330, 1], [-20, -13, 1, 0]] := by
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
    F2Mat.mul_ne_of_testBit (d := 24) (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide +kernel)
  have h0 : rep.toMat (gens 0) = a := congrFun toMat_gens 0
  have h1 : rep.toMat (gens 1) = b := congrFun toMat_gens 1
  rwa [h0, h1] at h

/-- The group `Co_1` is perfect. -/
theorem isPerfectGroup : IsPerfectGroup ConwayGroupCo1 :=
  isPerfectGroup_generatedBy_of_relations isUnit_a isUnit_b relations relations_eval _
    relations_span

/-- The group `Co_1` is not solvable, since it is perfect and nontrivial. -/
theorem not_isSolvableGroup : ¬ IsSolvableGroup ConwayGroupCo1 :=
  not_isSolvableGroup_generatedBy isUnit_a isUnit_b mul_ne isPerfectGroup

/-- The group `Co_1` is not nilpotent, since it is not solvable. -/
theorem not_isNilpotentGroup : ¬ IsNilpotentGroup ConwayGroupCo1 :=
  SimpleGroups.not_isNilpotentGroup_of_not_isSolvableGroup not_isSolvableGroup

end Catalogue.ConwayGroupCo1
