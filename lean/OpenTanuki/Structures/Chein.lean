import OpenTanuki.Structures.LoopVarieties
import Mathlib.Tactic.Group

/-! The Chein construction of a Moufang loop from a group. The second coordinate records whether
an element lies in the group or in its other coset. -/

namespace OpenTanuki.Structures

/-- The Chein loop on two copies of a group. -/
def CheinLoop (G : Type*) : Type _ := G × Bool

namespace CheinLoop

variable {G : Type*} [Group G]

private def mul : G × Bool → G × Bool → G × Bool
  | (a, false), (b, false) => (a * b, false)
  | (a, false), (b, true) => (b * a, true)
  | (a, true), (b, false) => (a * b⁻¹, true)
  | (a, true), (b, true) => (b⁻¹ * a, false)

private def inv : G × Bool → G × Bool
  | (a, false) => (a⁻¹, false)
  | (a, true) => (a, true)

instance : Loop (CheinLoop G) where
  mul := mul
  ldiv a b := mul (inv a) b
  rdiv a b := mul a (inv b)
  one := (1, false)
  mul_ldiv
    | (a, u), (b, v) => by
      change mul (a, u) (mul (inv (a, u)) (b, v)) = (b, v)
      cases u <;> cases v <;> simp [mul, inv]
  ldiv_mul
    | (a, u), (b, v) => by
      change mul (inv (a, u)) (mul (a, u) (b, v)) = (b, v)
      cases u <;> cases v <;> simp [mul, inv]
  rdiv_mul
    | (a, u), (b, v) => by
      change mul (mul (a, u) (inv (b, v))) (b, v) = (a, u)
      cases u <;> cases v <;> simp [mul, inv]
  mul_rdiv
    | (a, u), (b, v) => by
      change mul (mul (a, u) (b, v)) (inv (b, v)) = (a, u)
      cases u <;> cases v <;> simp [mul, inv]
  one_mul
    | (a, u) => by
      change mul (1, false) (a, u) = (a, u)
      cases u <;> simp [mul]
  mul_one
    | (a, u) => by
      change mul (a, u) (1, false) = (a, u)
      cases u <;> simp [mul]

instance [DecidableEq G] : DecidableEq (CheinLoop G) := inferInstanceAs (DecidableEq (G × Bool))
instance [Fintype G] : Fintype (CheinLoop G) := inferInstanceAs (Fintype (G × Bool))

/-- The Chein loop of any group satisfies the Moufang identity. -/
instance : IsMoufangLoop (CheinLoop G) where
  moufang
    | (a, u), (b, v), (c, w) => by
      change mul (mul (a, u) (b, v)) (mul (c, w) (a, u)) =
        mul (a, u) (mul (mul (b, v) (c, w)) (a, u))
      cases u <;> cases v <;> cases w <;> simp [mul] <;> group

end CheinLoop

end OpenTanuki.Structures
