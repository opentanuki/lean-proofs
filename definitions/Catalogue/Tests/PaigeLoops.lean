import Catalogue.PaigeLoopAlgebras
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.SetTheory.Cardinal.Finite

/-! Checks of the definition of the Paige loops against the record O000600. The norm-one split
octonions are the solutions of `ab - u ⬝ᵥ v = 1`, of which there are 120 over `𝔽_2` and 2160 over
`𝔽_3`, as counted outside Lean from `q^3(q^4 - 1)`; over `𝔽_2` the sign congruence is trivial, so
`M*(2)` has 120 elements. Over `𝔽_3` the elements `(1, e_1; 0, 1)` and `(1, 0; e_1, 1)` do not
commute modulo `±1`, and `(1, 0; e_1, 1)`, `(1, 0; e_2, 1)`, `(1, 0; e_3, 1)` do not associate
modulo `±1`, as the record states. -/

namespace Catalogue.Tests.PaigeLoops

open Catalogue OpenTanuki Structures PaigeLoops

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

instance : DecidableEq (Zorn (ZMod 3)) := inferInstanceAs (DecidableEq (Fin 8 → ZMod 3))

instance : DecidableEq (SplitOctonions (ZMod 3)) := inferInstanceAs (DecidableEq (Fin 8 → ZMod 3))

/-- An element of `Zorn F` has norm one, `x x̄ = x̄ x = 1`, exactly when `ab - u ⬝ᵥ v = 1`. -/
theorem normOne_iff {F : Type*} [Field F] (x : Zorn F) :
    (x * star x = 1 ∧ star x * x = 1) ↔ x 0 * x 7 - x 1 * x 4 - x 2 * x 5 - x 3 * x 6 = 1 := by
  have h1 : x * star x = (x 0 * x 7 - x 1 * x 4 - x 2 * x 5 - x 3 * x 6) • SplitOctonions.identity F :=
    SplitOctonions.mul_conjugation (R := F) x
  have h2 : star x * x = (x 0 * x 7 - x 1 * x 4 - x 2 * x 5 - x 3 * x 6) • SplitOctonions.identity F :=
    SplitOctonions.conjugation_mul (R := F) x
  rw [h1, h2, and_self]
  constructor
  · intro h
    have h0 : ((x 0 * x 7 - x 1 * x 4 - x 2 * x 5 - x 3 * x 6) • SplitOctonions.identity F) 0 =
        SplitOctonions.identity F 0 := congrFun h 0
    change (x 0 * x 7 - x 1 * x 4 - x 2 * x 5 - x 3 * x 6) * 1 = 1 at h0
    rwa [mul_one] at h0
  · intro h
    rw [h, one_smul]
    rfl

/-- The norm-one split octonions over `F` are the solutions of `ab - u ⬝ᵥ v = 1`. -/
def normOneEquiv (F : Type*) [Field F] :
    NormOneLoop F ≃ {x : Fin 8 → F // x 0 * x 7 - x 1 * x 4 - x 2 * x 5 - x 3 * x 6 = 1} :=
  Equiv.subtypeEquivRight fun x => normOne_iff (F := F) x

example : Nat.card (NormOneLoop (ZMod 2)) = 120 := by
  rw [Nat.card_congr (normOneEquiv (ZMod 2)), Nat.card_eq_fintype_card]
  decide +kernel

example : Nat.card (NormOneLoop (ZMod 3)) = 2160 := by
  rw [Nat.card_congr (normOneEquiv (ZMod 3)), Nat.card_eq_fintype_card]
  decide +kernel

/-- Over `𝔽_2` the classes modulo `±1` are single elements, so `M*(2)` has 120 elements. -/
example : Nat.card (PaigeLoops (ZMod 2)) = 120 := by
  have hinj : Function.Injective (PaigeLoops.mk (ZMod 2)) := by
    intro a b h
    rcases ((signCon (ZMod 2)).projection_eq_iff a b).mp h with h | h
    · exact h
    · apply Subtype.ext
      rw [h]
      funext k
      exact (show ∀ c : ZMod 2, -c = c by decide) _
  have hsurj : Function.Surjective (PaigeLoops.mk (ZMod 2)) := fun q =>
    Quotient.inductionOn q fun a => ⟨a, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ ⟨hinj, hsurj⟩), Nat.card_congr (normOneEquiv (ZMod 2)),
    Nat.card_eq_fintype_card]
  decide +kernel

/-- The element `(1, e_1; 0, 1)` of norm one over `𝔽_3`. -/
def x1 : NormOneLoop (ZMod 3) := ⟨(![1, 1, 0, 0, 0, 0, 0, 1] : Fin 8 → ZMod 3), (normOne_iff _).mpr (by decide)⟩

/-- The element `(1, 0; e_i, 1)` of norm one over `𝔽_3`. -/
def y (i : Fin 3) : NormOneLoop (ZMod 3) :=
  ⟨(fun k => if k = 0 ∨ k = 7 ∨ k.val = 4 + i.val then 1 else 0 : Fin 8 → ZMod 3), (normOne_iff _).mpr (by
    fin_cases i <;> decide)⟩

/-- Products of norm-one elements are Zorn products. -/
theorem val_mul (a b : NormOneLoop (ZMod 3)) :
    (a * b).val = SplitOctonions.zornProduct (ZMod 3) (a.val : Fin 8 → ZMod 3) (b.val : Fin 8 → ZMod 3) :=
  mul_def (ZMod 3) a.val b.val

/-! The record's witness of noncommutativity: `xy = (2, e_1; e_1, 1)` and `yx = (1, e_1; e_1, 2)` for
`x = (1, e_1; 0, 1)` and `y = (1, 0; e_1, 1)`, so `xy ≠ ±yx`. -/

example : PaigeLoops.mk (ZMod 3) (x1 * y 0) ≠ PaigeLoops.mk (ZMod 3) (y 0 * x1) := by
  intro h
  rcases ((signCon (ZMod 3)).projection_eq_iff _ _).mp h with h | h
  · have h0 := congrFun (congrArg Subtype.val h) 0
    rw [val_mul, val_mul] at h0
    revert h0; decide +kernel
  · have h1 := congrFun h 1
    rw [val_mul, val_mul] at h1
    revert h1; decide +kernel

/-! The record's witness of nonassociativity: the first entry of `(y_1 y_2) y_3` is `0` and that of
`y_1 (y_2 y_3)` is `1`, so the two products differ modulo `±1`. -/

example : PaigeLoops.mk (ZMod 3) ((y 0 * y 1) * y 2) ≠ PaigeLoops.mk (ZMod 3) (y 0 * (y 1 * y 2)) := by
  intro h
  rcases ((signCon (ZMod 3)).projection_eq_iff _ _).mp h with h | h
  · have h0 := congrFun (congrArg Subtype.val h) 0
    rw [val_mul, val_mul, val_mul, val_mul] at h0
    revert h0; decide +kernel
  · have h0 := congrFun h 0
    rw [val_mul, val_mul, val_mul, val_mul] at h0
    revert h0; decide +kernel

end Catalogue.Tests.PaigeLoops
