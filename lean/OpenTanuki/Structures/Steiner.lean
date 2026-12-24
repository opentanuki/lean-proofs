import OpenTanuki.Structures.Loop
import OpenTanuki.Structures.Table
import Mathlib.Data.Fintype.Option

/-! A Steiner triple system specified by its idempotent point operation. Adjoining an identity
and sending each point square to it gives the Steiner loop. -/

namespace OpenTanuki.Structures

/-- A Steiner triple system labeled by `Fin n`, with its operation extended by idempotence. -/
structure SteinerTable (n : ℕ) where
  table : OpTable n
  idempotent : ∀ a, table.get a a = a
  commutative : ∀ a b, table.get a b = table.get b a
  cancel : ∀ a b, table.get a (table.get a b) = b

/-- The points of a Steiner triple system with one extra element for the identity. -/
def SteinerLoop {n : ℕ} (_t : SteinerTable n) : Type := Option (Fin n)

namespace SteinerLoop

variable {n : ℕ} (t : SteinerTable n)

private def mul : Option (Fin n) → Option (Fin n) → Option (Fin n)
  | none, y => y
  | x, none => x
  | some x, some y => if x = y then none else some (t.table.get x y)

private theorem mul_comm (x y : Option (Fin n)) : mul t x y = mul t y x := by
  cases x <;> cases y <;> simp [mul, t.commutative, eq_comm]

private theorem mul_left_inverse (x y : Option (Fin n)) : mul t x (mul t x y) = y := by
  cases x with
  | none => rfl
  | some x =>
    cases y with
    | none => simp [mul]
    | some y =>
      by_cases h : x = y
      · simp [mul, h]
      · have ht : x ≠ t.table.get x y := by
          intro he
          exact h ((t.idempotent x).symm.trans ((congrArg (t.table.get x) he).trans (t.cancel x y)))
        simp [mul, h, ht, t.cancel]

instance : Loop (SteinerLoop t) where
  mul := mul t
  ldiv := mul t
  rdiv := mul t
  one := none
  mul_ldiv := mul_left_inverse t
  ldiv_mul := mul_left_inverse t
  rdiv_mul a b := by
    change mul t (mul t a b) b = a
    rw [mul_comm t (mul t a b) b, mul_comm t a b]
    exact mul_left_inverse t b a
  mul_rdiv a b := by
    change mul t (mul t a b) b = a
    rw [mul_comm t (mul t a b) b, mul_comm t a b]
    exact mul_left_inverse t b a
  one_mul _ := rfl
  mul_one x := by cases x <;> rfl

instance : DecidableEq (SteinerLoop t) := inferInstanceAs (DecidableEq (Option (Fin n)))
instance : Fintype (SteinerLoop t) := inferInstanceAs (Fintype (Option (Fin n)))

end SteinerLoop

end OpenTanuki.Structures
