import Catalogue.SteinerLoops
import Catalogue.Properties.Support.LoopsQuasigroups
import Catalogue.Properties.Support.UnprovedFoundationsLoops

/-! The properties of the Steiner loops `L(S)` that the record O000608 asserts.

* `L(S)` is commutative and totally symmetric, `x(xy) = y`, and it has the inverse property with
  every element its own inverse, because both divisions of `L(S)` are its product
  (`isCommutative`, `isTotallySymmetric`, `isIPLoop`).
* `L(S)` is diassociative, since two elements `x, y` lie in the subloop `{e, x, y, xy}`, whose
  elements associate (`isDiassociative`).
* A Moufang loop `L(S)` is associative (`isAssociative_of_isMoufangLoop`), since in a commutative
  Moufang loop with `x(xy) = y` the Moufang identity becomes `(xy)(xz) = yz`; so `L(S)` is not
  Moufang when it is not associative (`not_isMoufangLoop`).
* When `S` is not the system of points and lines of a projective space over `𝔽₂`, `L(S)` is neither
  associative nor Moufang (`not_isAssociative_of_not_isProjective`,
  `not_isMoufangLoop_of_not_isProjective`): an associative Steiner loop is an elementary abelian
  `2`-group, whose nonzero vectors with the lines `{x, y, x + y}` form a projective space. -/

namespace Catalogue

open OpenTanuki Structures Properties

namespace SteinerLoops

variable {v : ℕ} (t : SteinerTable v)

/-- The identity `e` of `L(S)`. -/
def e : SteinerLoops t := (none : Option (Fin v))

/-- The point of `L(S)` with the label `p`. -/
def pt (p : Fin v) : SteinerLoops t := (some p : Option (Fin v))

/-- Every element of `L(S)` is the identity `e` or a point. -/
theorem eq_e_or_pt (x : SteinerLoops t) : x = e t ∨ ∃ p, x = pt t p := by
  change Option (Fin v) at x
  cases x with
  | none => exact Or.inl rfl
  | some p => exact Or.inr ⟨p, rfl⟩

/-- The identity `e` is the identity of the loop. -/
theorem e_eq_one : e t = 1 :=
  rfl

/-- The product of two points: `pp = e`, and `pq` is the third point of the block through `p ≠ q`. -/
theorem pt_mul_pt (p q : Fin v) :
    pt t p * pt t q = if p = q then e t else pt t (t.table.get p q) :=
  rfl

/-- The Steiner loop `L(S)` of every Steiner triple system `S` is commutative. -/
theorem isCommutative : Properties.IsCommutative (SteinerLoops t) := by
  rw [isCommutative_iff]
  intro x y
  rcases eq_e_or_pt t x with rfl | ⟨p, rfl⟩
  · rw [e_eq_one, one_mul, mul_one]
  rcases eq_e_or_pt t y with rfl | ⟨q, rfl⟩
  · rw [e_eq_one, one_mul, mul_one]
  rw [pt_mul_pt, pt_mul_pt, t.commutative p q]
  by_cases hpq : p = q
  · subst hpq
    rfl
  · simp only [hpq, Ne.symm hpq, ite_false]

/-- In the Steiner loop `L(S)`, `x(xy) = y` for all `x, y`. -/
theorem mul_mul_cancel (x y : SteinerLoops t) : x * (x * y) = y :=
  Quasigroup.mul_ldiv x y

/-- The Steiner loop `L(S)` of every Steiner triple system `S` is totally symmetric: it is
commutative and `x(xy) = y`. -/
theorem isTotallySymmetric : IsTotallySymmetric (SteinerLoops t) :=
  ⟨isCommutative t, mul_mul_cancel t⟩

/-- The Steiner loop `L(S)` of every Steiner triple system `S` has the inverse property:
`x⁻¹(xy) = y = (yx)x⁻¹`, where every element is its own inverse. -/
instance isIPLoop : IsIPLoop (SteinerLoops t) where
  left_inverse x y := Quasigroup.mul_ldiv x y
  right_inverse x y := by
    rw [show Loop.rightInv x = x from mul_one x]
    exact Quasigroup.mul_rdiv y x

/-- The Steiner loop `L(S)` of every Steiner triple system `S` is diassociative: two elements `x, y`
lie in the subloop `{e, x, y, xy}`, whose elements associate. -/
theorem isDiassociative : IsDiassociative (SteinerLoops t) :=
  isDiassociative_of_cancel (isCommutative t) (mul_mul_cancel t)

/-- A Steiner loop `L(S)` that is a Moufang loop is associative. -/
theorem isAssociative_of_isMoufangLoop [IsMoufangLoop (SteinerLoops t)] :
    Properties.IsAssociative (SteinerLoops t) :=
  isAssociative_of_isMoufangLoop_of_cancel (isCommutative t) (mul_mul_cancel t)

/-- A Steiner loop `L(S)` that is not associative is not a Moufang loop. -/
theorem not_isMoufangLoop (h : ¬Properties.IsAssociative (SteinerLoops t)) :
    ¬IsMoufangLoop (SteinerLoops t) :=
  fun _ => h (isAssociative_of_isMoufangLoop t)

/-- Let `S` be a Steiner triple system that is not the system of points and lines of a projective
space over `𝔽₂`. Then the Steiner loop `L(S)` is not associative, since an associative Steiner loop
is an elementary abelian `2`-group `𝔽₂ᵐ` whose nonzero vectors are the points and in which the third
point of the block through two points is their sum. -/
theorem not_isAssociative_of_not_isProjective (h : ¬ IsProjectiveSteinerTable t) :
    ¬ Properties.IsAssociative (SteinerLoops t) :=
  fun ha => h (isProjectiveSteinerTable_of_isAssociative t ha)

/-- Let `S` be a Steiner triple system that is not the system of points and lines of a projective
space over `𝔽₂`. Then the Steiner loop `L(S)` is not a Moufang loop, since a Moufang Steiner loop is
associative. -/
theorem not_isMoufangLoop_of_not_isProjective (h : ¬ IsProjectiveSteinerTable t) :
    ¬ IsMoufangLoop (SteinerLoops t) :=
  not_isMoufangLoop t (not_isAssociative_of_not_isProjective t h)

end SteinerLoops

end Catalogue
