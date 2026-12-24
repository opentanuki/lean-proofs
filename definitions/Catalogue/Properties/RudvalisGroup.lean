import Catalogue.RudvalisGroup
import Catalogue.Properties.Support.SimpleGroupsMatrices
import Catalogue.Properties.Support.UnprovedSimpleGroups

/-! The properties of `Ru` that the record O000531 asserts.

* `Ru` is not abelian (`not_isCommutative`), since its standard generators do not commute, and
  hence not cyclic (`not_isCyclicGroup`).
* `Ru` is perfect (`isPerfectGroup`): its standard generators satisfy relations whose exponent
  sums span `ℤ²`, checked by evaluating the words on the matrices, so their images in the
  abelianization are trivial. Being perfect and nontrivial, it is not solvable
  (`not_isSolvableGroup`), hence not nilpotent (`not_isNilpotentGroup`). -/

namespace Catalogue.RudvalisGroup

open Catalogue.Properties Catalogue.SimpleGroupsMatrices
open Catalogue.Properties.UnprovedSimpleGroups GenWord

set_option maxRecDepth 100000 in
/-- The rows of the inverse `b^{3}` of the standard generator `b`, which has order 4, encoded
as in `bRows`. -/
def bInvRows : List ℕ :=
  [206988465,
   255246891,
   173219408,
   256922849,
   85848477,
   150973691,
   226804112,
   142486936,
   250005871,
   63987000,
   167665617,
   86521992,
   168345337,
   204294345,
   179790488,
   196022991,
   192454711,
   140431691,
   79446260,
   159128694,
   241831912,
   230411728,
   22248565,
   95791796,
   187271028,
   219789696,
   228875340,
   31145836]

/-- The inverse of the standard generator `b`. -/
def bInv : Matrix (Fin 28) (Fin 28) (ZMod 2) := matrixOfRows 2 28 bInvRows

/-- The group `Ru` is not abelian: its standard generator `a` is an involution, `b` is
invertible, and the entries of `ab` and `ba` in row 0 and column 1 differ. -/
theorem not_isCommutative : ¬ IsCommutative RudvalisGroup :=
  Properties.SimpleGroupsMatrices.not_isCommutative_generatedBy (b' := bInv) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) 0 1 (by decide +kernel)

/-- The group `Ru` is not cyclic. -/
theorem not_isCyclicGroup : ¬ IsCyclicGroup RudvalisGroup :=
  SimpleGroups.not_isCyclicGroup_of_not_isCommutative not_isCommutative

/-! ### Relations of the standard generators

The perfectness of the group follows from the relations `a^2 = 1`, `b^{4} = 1`, `(ab)^{13} = 1`, `(abab^{2})^{29} = 1` of its standard
generators, checked by evaluating the words on the matrices, since integer combinations of their
exponent sums give `(1, 0)` and `(0, 1)`. -/

/-- The representation of the `28 × 28` matrices over `𝔽_2` used to check relations: numbers whose bit `28 i + j` is the entry `(i, j)`, multiplied with bitwise operations on whole matrices. -/
abbrev rep : MatRep (Matrix (Fin 28) (Fin 28) (ZMod 2)) (ℕ) :=
  F2Mat.rep 28 (by decide)

/-- The standard generators `a` and `b` in the representation `rep`. -/
def gens : Fin 2 → ℕ := ![F2Mat.enc 28 aRows, F2Mat.enc 28 bRows]

/-- The representation `gens` represents the standard generators. -/
theorem toMat_gens : rep.toMat ∘ gens = ![a, b] := by
  funext i
  fin_cases i
  · exact F2Mat.toMat_enc 28 aRows (by decide +kernel)
  · exact F2Mat.toMat_enc 28 bRows (by decide +kernel)

/-- The words `a^2`, `b^{4}`, `(ab)^{13}`, `(abab^{2})^{29}` in the standard generators. -/
def relations : List (GenWord 2) :=
  [pow (gen 0) 2,
    pow (gen 1) 4,
    pow (mul (gen 0) (gen 1)) 13,
    pow (mul (mul (gen 0) (gen 1)) (mul (gen 0) (pow (gen 1) 2))) 29]

/-- The relation `a^2 = 1` holds in the representation `rep`. -/
theorem check_0 : rep.evalWord gens (pow (gen 0) 2) = rep.one := by
  decide +kernel

/-- The relation `b^{4} = 1` holds in the representation `rep`. -/
theorem check_1 : rep.evalWord gens (pow (gen 1) 4) = rep.one := by
  decide +kernel

/-- The relation `(ab)^{13} = 1` holds in the representation `rep`. -/
theorem check_2 : rep.evalWord gens (pow (mul (gen 0) (gen 1)) 13) = rep.one := by
  decide +kernel

/-- The relation `(abab^{2})^{29} = 1` holds in the representation `rep`. -/
theorem check_3 : rep.evalWord gens (pow (mul (mul (gen 0) (gen 1)) (mul (gen 0) (pow (gen 1) 2))) 29) = rep.one := by
  decide +kernel


/-- The standard generators satisfy `a^2 = 1`, `b^{4} = 1`, `(ab)^{13} = 1`, `(abab^{2})^{29} = 1`. -/
theorem relations_eval : ∀ r ∈ relations, r.eval ![a, b] = 1 := by
  rw [← toMat_gens]
  intro r hr
  simp only [relations, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  exacts [rep.eval_eq_one gens _ check_0, rep.eval_eq_one gens _ check_1, rep.eval_eq_one gens _ check_2, rep.eval_eq_one gens _ check_3]

/-- Integer combinations of the exponent sums of the relations give `(1, 0)` and `(0, 1)`. -/
theorem relations_span : SpansUnitVectors relations ![[540, 364, -25, -13], [-42, -28, 2, 1]] := by
  decide

/-- The standard generator `a` is invertible, since `a^2 = 1`. -/
theorem isUnit_a : IsUnit a :=
  IsUnit.of_pow_eq_one (show a ^ 2 = 1 from relations_eval (pow (gen 0) 2) List.mem_cons_self)
    two_ne_zero

/-- The standard generator `b` is invertible, since `b^{4} = 1`. -/
theorem isUnit_b : IsUnit b :=
  IsUnit.of_pow_eq_one (show b ^ 4 = 1 from
    relations_eval (pow (gen 1) 4) (List.mem_cons_of_mem _ List.mem_cons_self)) (by decide)

/-- The standard generators do not commute: the entries `(0, 1)` of `ab` and `ba` differ. -/
theorem mul_ne : a * b ≠ b * a := by
  have h : rep.toMat (gens 0) * rep.toMat (gens 1) ≠ rep.toMat (gens 1) * rep.toMat (gens 0) :=
    F2Mat.mul_ne_of_testBit (d := 28) (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide +kernel)
  have h0 : rep.toMat (gens 0) = a := congrFun toMat_gens 0
  have h1 : rep.toMat (gens 1) = b := congrFun toMat_gens 1
  rwa [h0, h1] at h

/-- The group `Ru` is perfect. -/
theorem isPerfectGroup : IsPerfectGroup RudvalisGroup :=
  isPerfectGroup_generatedBy_of_relations isUnit_a isUnit_b relations relations_eval _
    relations_span

/-- The group `Ru` is not solvable, since it is perfect and nontrivial. -/
theorem not_isSolvableGroup : ¬ IsSolvableGroup RudvalisGroup :=
  not_isSolvableGroup_generatedBy isUnit_a isUnit_b mul_ne isPerfectGroup

/-- The group `Ru` is not nilpotent, since it is not solvable. -/
theorem not_isNilpotentGroup : ¬ IsNilpotentGroup RudvalisGroup :=
  SimpleGroups.not_isNilpotentGroup_of_not_isSolvableGroup not_isSolvableGroup

end Catalogue.RudvalisGroup
