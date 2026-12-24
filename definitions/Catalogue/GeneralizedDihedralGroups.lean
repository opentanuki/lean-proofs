import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-! O000706 (Generalized dihedral groups). For a finite abelian group `A`, written additively, the
generalized dihedral group `Dih(A) := A ⋊ C_2` has the elements `(a, b)` with `a : A` and
`b : ZMod 2`, standing for `a s^b`, and the product `(a, b)(a', b') := (a + (-1)^b a', b + b')`. -/

namespace Catalogue

/-- The element `a s^b` of the generalized dihedral group `Dih(A)`, for `a : A` and `b : ZMod 2`. -/
@[ext]
structure GeneralizedDihedralGroups (A : Type*) where
  /-- The component `a` in `A`. -/
  a : A
  /-- The exponent `b` of the involution `s`, modulo `2`. -/
  b : ZMod 2
  deriving DecidableEq

namespace GeneralizedDihedralGroups

variable {A : Type*} [AddCommGroup A]

/-- The action `a ↦ (-1)^b a` of `s^b` on `A`. -/
def act (b : ZMod 2) (a : A) : A := if b = 0 then a else -a

theorem act_add (b : ZMod 2) (a a' : A) : act b (a + a') = act b a + act b a' := by
  unfold act; split_ifs <;> abel

theorem act_act (b b' : ZMod 2) (a : A) : act b (act b' a) = act (b + b') a := by
  have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases h01 b with rfl | rfl <;> rcases h01 b' with rfl | rfl <;> simp [act, h10, h11]

/-- The product `(a, b)(a', b') := (a + (-1)^b a', b + b')`. -/
instance : Mul (GeneralizedDihedralGroups A) := ⟨fun x y => ⟨x.a + act x.b y.a, x.b + y.b⟩⟩

/-- The identity `(0, 0)`. -/
instance : One (GeneralizedDihedralGroups A) := ⟨⟨0, 0⟩⟩

/-- The inverse `(a, b)⁻¹ := (-(-1)^b a, b)`. -/
instance : Inv (GeneralizedDihedralGroups A) := ⟨fun x => ⟨-act x.b x.a, x.b⟩⟩

/-- The component in `A` of a product. -/
theorem mul_a (x y : GeneralizedDihedralGroups A) : (x * y).a = x.a + act x.b y.a := rfl

/-- The exponent of `s` in a product. -/
theorem mul_b (x y : GeneralizedDihedralGroups A) : (x * y).b = x.b + y.b := rfl

/-- The generalized dihedral group of `A` is a group. -/
instance : Group (GeneralizedDihedralGroups A) :=
  Group.ofLeftAxioms
    (fun x y z => by
      ext
      · simp only [mul_a, mul_b, act_add, act_act, add_assoc]
      · simp only [mul_b, add_assoc])
    (fun x => by
      ext
      · show 0 + act 0 x.a = x.a
        simp [act]
      · show (0 : ZMod 2) + x.b = x.b
        simp)
    (fun x => by
      ext
      · show -act x.b x.a + act x.b x.a = 0
        abel
      · show x.b + x.b = 0
        exact (by decide : ∀ b : ZMod 2, b + b = 0) x.b)

/-- The generalized dihedral group of a finite group is finite, with the pairs `(a, b)` as its
elements. -/
def equivProd : GeneralizedDihedralGroups A ≃ A × ZMod 2 where
  toFun x := (x.a, x.b)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype A] : Fintype (GeneralizedDihedralGroups A) := Fintype.ofEquiv _ equivProd.symm

end GeneralizedDihedralGroups

end Catalogue
