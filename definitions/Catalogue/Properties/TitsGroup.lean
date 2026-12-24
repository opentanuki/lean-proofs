import Catalogue.TitsGroup
import Catalogue.Properties.Support.SimpleGroupsMatrices
import Catalogue.Properties.Support.UnprovedSimpleGroups

/-! The properties of `²F₄(2)'` that the record O000518 asserts.

* `²F₄(2)'` is not abelian (`not_isCommutative`), since its standard generators do not commute, and
  hence not cyclic (`not_isCyclicGroup`).
* `²F₄(2)'` is perfect (`isPerfectGroup`): its standard generators satisfy relations whose exponent
  sums span `ℤ²`, checked by evaluating the words on the matrices, so their images in the
  abelianization are trivial. Being perfect and nontrivial, it is not solvable
  (`not_isSolvableGroup`), hence not nilpotent (`not_isNilpotentGroup`). -/

namespace Catalogue.TitsGroup

open Catalogue.Properties Catalogue.SimpleGroupsMatrices
open Catalogue.Properties.UnprovedSimpleGroups GenWord

set_option maxRecDepth 100000 in
/-- The rows of the inverse `b^{2}` of the standard generator `b`, which has order 3, encoded
as in `bRows`. -/
def bInvRows : List ℕ :=
  [46540421,
   62217207,
   63125964,
   14241820,
   1795163,
   8330244,
   13385597,
   34981829,
   14307079,
   65707157,
   3465582,
   59674413,
   46433066,
   42275582,
   25965136,
   59550209,
   32433081,
   31878235,
   54140494,
   65207990,
   16105146,
   10911591,
   43342074,
   16020474,
   3597473,
   60583332]

/-- The inverse of the standard generator `b`. -/
def bInv : Matrix (Fin 26) (Fin 26) (ZMod 2) := matrixOfRows 2 26 bInvRows

/-- The group `²F₄(2)'` is not abelian: its standard generator `a` is an involution, `b` is
invertible, and the entries of `ab` and `ba` in row 0 and column 1 differ. -/
theorem not_isCommutative : ¬ IsCommutative TitsGroup :=
  Properties.SimpleGroupsMatrices.not_isCommutative_generatedBy (b' := bInv) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) 0 1 (by decide +kernel)

/-- The group `²F₄(2)'` is not cyclic. -/
theorem not_isCyclicGroup : ¬ IsCyclicGroup TitsGroup :=
  SimpleGroups.not_isCyclicGroup_of_not_isCommutative not_isCommutative

/-! ### Relations of the standard generators

The perfectness of the group follows from the relations `a^2 = 1`, `b^{3} = 1`, `(ab)^{13} = 1` of its standard
generators, checked by evaluating the words on the matrices, since integer combinations of their
exponent sums give `(1, 0)` and `(0, 1)`. -/

/-- The representation of the `26 × 26` matrices over `𝔽_2` used to check relations: numbers whose bit `26 i + j` is the entry `(i, j)`, multiplied with bitwise operations on whole matrices. -/
abbrev rep : MatRep (Matrix (Fin 26) (Fin 26) (ZMod 2)) (ℕ) :=
  F2Mat.rep 26 (by decide)

/-- The standard generators `a` and `b` in the representation `rep`. -/
def gens : Fin 2 → ℕ := ![F2Mat.enc 26 aRows, F2Mat.enc 26 bRows]

/-- The representation `gens` represents the standard generators. -/
theorem toMat_gens : rep.toMat ∘ gens = ![a, b] := by
  funext i
  fin_cases i
  · exact F2Mat.toMat_enc 26 aRows (by decide +kernel)
  · exact F2Mat.toMat_enc 26 bRows (by decide +kernel)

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

/-- The standard generators do not commute: the entries `(0, 1)` of `ab` and `ba` differ. -/
theorem mul_ne : a * b ≠ b * a := by
  have h : rep.toMat (gens 0) * rep.toMat (gens 1) ≠ rep.toMat (gens 1) * rep.toMat (gens 0) :=
    F2Mat.mul_ne_of_testBit (d := 26) (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide +kernel)
  have h0 : rep.toMat (gens 0) = a := congrFun toMat_gens 0
  have h1 : rep.toMat (gens 1) = b := congrFun toMat_gens 1
  rwa [h0, h1] at h

/-- The group `²F₄(2)'` is perfect. -/
theorem isPerfectGroup : IsPerfectGroup TitsGroup :=
  isPerfectGroup_generatedBy_of_relations isUnit_a isUnit_b relations relations_eval _
    relations_span

/-- The group `²F₄(2)'` is not solvable, since it is perfect and nontrivial. -/
theorem not_isSolvableGroup : ¬ IsSolvableGroup TitsGroup :=
  not_isSolvableGroup_generatedBy isUnit_a isUnit_b mul_ne isPerfectGroup

/-- The group `²F₄(2)'` is not nilpotent, since it is not solvable. -/
theorem not_isNilpotentGroup : ¬ IsNilpotentGroup TitsGroup :=
  SimpleGroups.not_isNilpotentGroup_of_not_isSolvableGroup not_isSolvableGroup

end Catalogue.TitsGroup
