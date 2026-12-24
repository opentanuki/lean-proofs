import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Basic.SetLike.Basic
import Mathlib.Logic.Equiv.Defs

/-! Quasigroups with specified left and right divisions. These divisions are uniquely determined
by the multiplication, and multiplicative maps preserve them. -/

namespace OpenTanuki.Structures

/-- A magma in which left and right multiplication have specified inverses. -/
class Quasigroup (Q : Type*) extends Mul Q where
  ldiv : Q → Q → Q
  rdiv : Q → Q → Q
  mul_ldiv : ∀ a b, a * ldiv a b = b
  ldiv_mul : ∀ a b, ldiv a (a * b) = b
  rdiv_mul : ∀ a b, rdiv a b * b = a
  mul_rdiv : ∀ a b, rdiv (a * b) b = a

scoped infixl:70 " ∖ₗ " => Quasigroup.ldiv
scoped infixl:70 " /ᵣ " => Quasigroup.rdiv

namespace Quasigroup

attribute [simp] mul_ldiv ldiv_mul rdiv_mul mul_rdiv

variable {Q P : Type*}

/-- Left multiplication and left division determine a permutation of the quasigroup. -/
def mulLeft [Quasigroup Q] (a : Q) : Equiv.Perm Q where
  toFun b := a * b
  invFun b := a ∖ₗ b
  left_inv := ldiv_mul a
  right_inv := mul_ldiv a

/-- Right multiplication and right division determine a permutation of the quasigroup. -/
def mulRight [Quasigroup Q] (b : Q) : Equiv.Perm Q where
  toFun a := a * b
  invFun a := a /ᵣ b
  left_inv a := mul_rdiv a b
  right_inv a := rdiv_mul a b

/-- Left multiplication in a quasigroup is bijective. -/
theorem mulLeft_bijective [Quasigroup Q] (a : Q) : Function.Bijective (a * ·) := by
  exact (mulLeft a).bijective

/-- Right multiplication in a quasigroup is bijective. -/
theorem mulRight_bijective [Quasigroup Q] (b : Q) : Function.Bijective (· * b) := by
  exact (mulRight b).bijective

/-- Bijective left and right multiplications equip a magma with a quasigroup structure. -/
@[instance_reducible] noncomputable def ofBijective [Mul Q] (hl : ∀ a : Q, Function.Bijective (a * ·))
    (hr : ∀ b : Q, Function.Bijective (· * b)) : Quasigroup Q where
  toMul := ‹Mul Q›
  ldiv a := (Equiv.ofBijective (a * ·) (hl a)).symm
  rdiv a b := (Equiv.ofBijective (· * b) (hr b)).symm a
  mul_ldiv a b := (Equiv.ofBijective (a * ·) (hl a)).apply_symm_apply b
  ldiv_mul a b := (Equiv.ofBijective (a * ·) (hl a)).symm_apply_apply b
  rdiv_mul a b := (Equiv.ofBijective (· * b) (hr b)).apply_symm_apply a
  mul_rdiv a b := (Equiv.ofBijective (· * b) (hr b)).symm_apply_apply a

/-- Two quasigroup structures with the same multiplication are equal. -/
theorem ext_mul {s t : Quasigroup Q} (h : s.toMul = t.toMul) : s = t := by
  cases s with
  | @mk sm sl sr _ hsl₂ _ hsr₂ =>
    cases t with
    | @mk tm tl tr htl₁ _ htr₁ _ =>
      cases h
      have hl : sl = tl := funext fun a => funext fun b => by
        simpa only [htl₁] using hsl₂ a (tl a b)
      have hr : sr = tr := funext fun a => funext fun b => by
        simpa only [htr₁] using hsr₂ (tr a b) b
      cases hl
      cases hr
      rfl

/-- A multiplicative map of quasigroups preserves left division. -/
theorem map_ldiv [Quasigroup Q] [Quasigroup P] (f : Q →ₙ* P) (a b : Q) :
    f (a ∖ₗ b) = f a ∖ₗ f b := by
  apply (mulLeft_bijective (f a)).injective
  change f a * f (a ∖ₗ b) = f a * (f a ∖ₗ f b)
  rw [← map_mul, mul_ldiv, mul_ldiv]

/-- A multiplicative map of quasigroups preserves right division. -/
theorem map_rdiv [Quasigroup Q] [Quasigroup P] (f : Q →ₙ* P) (a b : Q) :
    f (a /ᵣ b) = f a /ᵣ f b := by
  apply (mulRight_bijective (f b)).injective
  change f (a /ᵣ b) * f b = (f a /ᵣ f b) * f b
  rw [← map_mul, rdiv_mul, rdiv_mul]

/-- An isotopy transports multiplication by independent equivalences in its three roles. -/
def IsIsotopy [Mul Q] [Mul P] (a b c : Q ≃ P) : Prop := ∀ x y, c (x * y) = a x * b y

/-- The product of two quasigroups has coordinatewise multiplication and division. -/
instance [Quasigroup Q] [Quasigroup P] : Quasigroup (Q × P) where
  toMul := ⟨fun a b => (a.1 * b.1, a.2 * b.2)⟩
  ldiv a b := (a.1 ∖ₗ b.1, a.2 ∖ₗ b.2)
  rdiv a b := (a.1 /ᵣ b.1, a.2 /ᵣ b.2)
  mul_ldiv a b := Prod.ext (mul_ldiv a.1 b.1) (mul_ldiv a.2 b.2)
  ldiv_mul a b := Prod.ext (ldiv_mul a.1 b.1) (ldiv_mul a.2 b.2)
  rdiv_mul a b := Prod.ext (rdiv_mul a.1 b.1) (rdiv_mul a.2 b.2)
  mul_rdiv a b := Prod.ext (mul_rdiv a.1 b.1) (mul_rdiv a.2 b.2)

end Quasigroup

/-- A subset closed under the three quasigroup operations. -/
structure Subquasigroup (Q : Type*) [Quasigroup Q] where
  carrier : Set Q
  mul_mem' : ∀ {a b}, a ∈ carrier → b ∈ carrier → a * b ∈ carrier
  ldiv_mem' : ∀ {a b}, a ∈ carrier → b ∈ carrier → a ∖ₗ b ∈ carrier
  rdiv_mem' : ∀ {a b}, a ∈ carrier → b ∈ carrier → a /ᵣ b ∈ carrier

namespace Subquasigroup

variable {Q : Type*} [Quasigroup Q]

instance : SetLike (Subquasigroup Q) Q where
  coe := carrier
  coe_injective := by
    intro A B h
    cases A
    cases B
    cases h
    rfl

/-- Each closed subset inherits the quasigroup operations on its elements. -/
instance (S : Subquasigroup Q) : Quasigroup S where
  mul a b := ⟨a.val * b.val, S.mul_mem' a.prop b.prop⟩
  ldiv a b := ⟨a.val ∖ₗ b.val, S.ldiv_mem' a.prop b.prop⟩
  rdiv a b := ⟨a.val /ᵣ b.val, S.rdiv_mem' a.prop b.prop⟩
  mul_ldiv a b := Subtype.ext (Quasigroup.mul_ldiv a.val b.val)
  ldiv_mul a b := Subtype.ext (Quasigroup.ldiv_mul a.val b.val)
  rdiv_mul a b := Subtype.ext (Quasigroup.rdiv_mul a.val b.val)
  mul_rdiv a b := Subtype.ext (Quasigroup.mul_rdiv a.val b.val)

end Subquasigroup

end OpenTanuki.Structures
