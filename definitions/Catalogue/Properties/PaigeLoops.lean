import Catalogue.PaigeLoops
import Catalogue.Properties.Support.LoopsQuasigroups
import Catalogue.Properties.Support.UnprovedFoundationsMoufang

/-! The properties of the Paige loops `M*(q)` that the record O000600 asserts, proved for the
quotient `M*(F)` of the norm-one split octonions over every field `F` by `±1`.

* The loop `M(F)` of norm-one split octonions is a Moufang loop, because the split octonions are
  alternative (`isMoufangLoop_normOneLoop`), and the Moufang identity passes to the quotient `M*(F)`
  (`isMoufangLoop`), which therefore has the inverse property (`isIPLoop`).
* With the unit vectors `e₁, e₂, e₃` of `F³`, the norm-one elements `x := (1, 0; e₁, 1)`,
  `y := (1, 0; e₂, 1)`, and `z := (1, 0; e₃, 1)` give `(xy)z` with first entry `0` and `x(yz)` with
  first entry `1`, so `(xy)z ≠ ±x(yz)` and `M*(F)` is not associative (`not_isAssociative`).
* The norm-one elements `x := (1, e₁; 0, 1)` and `y := (1, 0; e₁, 1)` have
  `xy = (2, e₁; e₁, 1)` and `yx = (1, e₁; e₁, 2)`, so `xy ≠ ±yx` and `M*(F)` is not commutative
  (`not_isCommutative`).
* `M*(F)` is diassociative (`isDiassociative`), by Moufang's theorem. -/

namespace Catalogue

open OpenTanuki Structures Properties

namespace PaigeLoops

section NormOne

variable (F : Type*) [CommRing F]

/-- The loop `M(F)` of norm-one split octonions over a commutative ring `F` is a Moufang loop,
because the split octonions are alternative. -/
instance isMoufangLoop_normOneLoop : IsMoufangLoop (NormOneLoop F) :=
  NormOne.isMoufangLoop (isAlternative F)

/-- The split octonion with coordinates `v = (a, u₁, u₂, u₃, v₁, v₂, v₃, b)` of norm
`ab - u ⬝ᵥ v = 1`, as an element of `M(F)`. -/
def normOneOf (v : Fin 8 → F) (h : v 0 * v 7 - v 1 * v 4 - v 2 * v 5 - v 3 * v 6 = 1) :
    NormOneLoop F :=
  ⟨v, by
    constructor
    · have hv := SplitOctonions.mul_conjugation (R := F) v
      rw [h, one_smul] at hv
      exact hv
    · have hv := SplitOctonions.conjugation_mul (R := F) v
      rw [h, one_smul] at hv
      exact hv⟩

/-- The product in `M(F)` is the product of split octonions. -/
theorem val_mul (x y : NormOneLoop F) : (x * y).val = x.val * y.val :=
  rfl

end NormOne

variable (F : Type*) [Field F]

/-- The quotient map `M(F) → M*(F)` is surjective. -/
theorem projection_surjective : Function.Surjective (signCon F).projection := fun q =>
  Quotient.exists_rep q

/-- The Paige loop `M*(F)` over every field `F` is a Moufang loop: `(xy)(zx) = x((yz)x)` for all
`x, y, z ∈ M*(F)`. -/
theorem isMoufangLoop : IsMoufangLoop (PaigeLoops F) :=
  isMoufangLoop_of_surjective (signCon F).projection (projection_surjective F)

/-- The Paige loop `M*(F)` over every field `F` has the inverse property, as every Moufang loop
does. -/
theorem isIPLoop : IsIPLoop (PaigeLoops F) :=
  haveI := isMoufangLoop F
  inferInstance

/-- The classes of two norm-one split octonions agree exactly when the octonions agree up to
sign. -/
theorem mk_eq_mk_iff (x y : NormOneLoop F) : mk F x = mk F y ↔ x = y ∨ x.val = -y.val :=
  (signCon F).projection_eq_iff x y

/-- The class of a product is the product of the classes. -/
theorem mk_mul (x y : NormOneLoop F) : mk F (x * y) = mk F x * mk F y :=
  rfl

/-- The norm-one element `(1, 0; e₁, 1)`. -/
def x₁ : NormOneLoop F := normOneOf F ![1, 0, 0, 0, 1, 0, 0, 1] (by simp)

/-- The norm-one element `(1, 0; e₂, 1)`. -/
def x₂ : NormOneLoop F := normOneOf F ![1, 0, 0, 0, 0, 1, 0, 1] (by simp)

/-- The norm-one element `(1, 0; e₃, 1)`. -/
def x₃ : NormOneLoop F := normOneOf F ![1, 0, 0, 0, 0, 0, 1, 1] (by simp)

/-- The norm-one element `(1, e₁; 0, 1)`. -/
def y₁ : NormOneLoop F := normOneOf F ![1, 1, 0, 0, 0, 0, 0, 1] (by simp)

/-- The first entry of `(x₁x₂)x₃` is `0`. -/
theorem assoc_left_zero : (x₁ F * x₂ F * x₃ F).val 0 = 0 := by
  rw [val_mul, val_mul, mul_def, mul_def]
  simp [x₁, x₂, x₃, normOneOf, SplitOctonions.zornProduct, cross_apply, dotProduct,
    Fin.sum_univ_three]

/-- The first entry of `x₁(x₂x₃)` is `1`. -/
theorem assoc_right_zero : (x₁ F * (x₂ F * x₃ F)).val 0 = 1 := by
  rw [val_mul, val_mul, mul_def, mul_def]
  simp [x₁, x₂, x₃, normOneOf, SplitOctonions.zornProduct, cross_apply, dotProduct,
    Fin.sum_univ_three]

/-- The Paige loop `M*(F)` over every field `F` is not associative: `(xy)z ≠ ±x(yz)` for
`x := (1, 0; e₁, 1)`, `y := (1, 0; e₂, 1)`, and `z := (1, 0; e₃, 1)`. -/
theorem not_isAssociative : ¬Properties.IsAssociative (PaigeLoops F) := by
  intro h
  have hxyz := isAssociative_iff.1 h (mk F (x₁ F)) (mk F (x₂ F)) (mk F (x₃ F))
  rw [← mk_mul, ← mk_mul, ← mk_mul, ← mk_mul, mk_eq_mk_iff] at hxyz
  rcases hxyz with h' | h'
  · have h0 := congrArg (fun w : NormOneLoop F => w.val 0) h'
    simp only [assoc_left_zero, assoc_right_zero] at h0
    exact zero_ne_one h0
  · have h0 := congrFun h' 0
    rw [assoc_left_zero] at h0
    change (0 : F) = -(x₁ F * (x₂ F * x₃ F)).val 0 at h0
    rw [assoc_right_zero] at h0
    exact one_ne_zero (neg_eq_zero.1 h0.symm)

/-- The coordinates `0`, `1`, `7` of `y₁x₁` and `x₁y₁` are `2, 1, 1` and `1, 1, 2`. -/
theorem comm_coords : (y₁ F * x₁ F).val 0 = 2 ∧ (y₁ F * x₁ F).val 1 = 1 ∧
    (x₁ F * y₁ F).val 0 = 1 ∧ (x₁ F * y₁ F).val 1 = 1 := by
  rw [val_mul, val_mul, mul_def, mul_def]
  simp [x₁, y₁, normOneOf, SplitOctonions.zornProduct, cross_apply, dotProduct,
    Fin.sum_univ_three]
  norm_num

/-- The Paige loop `M*(F)` over every field `F` is not commutative: `xy ≠ ±yx` for
`x := (1, e₁; 0, 1)` and `y := (1, 0; e₁, 1)`. -/
theorem not_isCommutative : ¬Properties.IsCommutative (PaigeLoops F) := by
  intro h
  have hxy := isCommutative_iff.1 h (mk F (y₁ F)) (mk F (x₁ F))
  rw [← mk_mul, ← mk_mul, mk_eq_mk_iff] at hxy
  obtain ⟨h0, h1, h0', h1'⟩ := comm_coords F
  rcases hxy with h' | h'
  · have h2 := congrArg (fun w : NormOneLoop F => w.val 0) h'
    simp only [h0, h0'] at h2
    exact one_ne_zero (by linear_combination h2)
  · have h2 := congrFun h' 0
    have h3 := congrFun h' 1
    change (y₁ F * x₁ F).val 0 = -(x₁ F * y₁ F).val 0 at h2
    change (y₁ F * x₁ F).val 1 = -(x₁ F * y₁ F).val 1 at h3
    rw [h0, h0'] at h2
    rw [h1, h1'] at h3
    exact one_ne_zero (by linear_combination h2 - h3)

/-- The Paige loop `M*(F)` over every field `F` is diassociative: any two elements generate an
associative subloop, by Moufang's theorem, since `M*(F)` is a Moufang loop. -/
theorem isDiassociative : IsDiassociative (PaigeLoops F) :=
  haveI := isMoufangLoop F
  Moufang.isDiassociative_of_isMoufangLoop

end PaigeLoops

end Catalogue
