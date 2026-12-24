import OpenTanuki.Structures.LoopVarieties
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-! Code-loop multiplication from a factor set of a doubly even binary code. Both divisions
solve the second-coordinate equation first and then recover the sign coordinate. -/

namespace OpenTanuki.Structures

variable {n : ℕ}

/-- The support of a binary word consists of its coordinates equal to one. -/
def binarySupport (x : Fin n → ZMod 2) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i = 1

/-- Every word of a doubly even binary linear code has weight divisible by four. -/
def IsDoublyEven (C : Submodule (ZMod 2) (Fin n → ZMod 2)) : Prop :=
  ∀ x : C, 4 ∣ (binarySupport x.val).card

/-- A normalized factor set with square, commutator, and associator prescribed by the code. -/
structure CodeFactorSet (C : Submodule (ZMod 2) (Fin n → ZMod 2)) where
  value : C → C → ZMod 2
  zero_left : ∀ x, value 0 x = 0
  zero_right : ∀ x, value x 0 = 0
  square : ∀ x, value x x = ((binarySupport x.val).card / 4 : ℕ)
  commutator : ∀ x y, value x y + value y x =
    (((binarySupport x.val) ∩ (binarySupport y.val)).card / 2 : ℕ)
  associator : ∀ x y z, value x y + value (x + y) z + value y z + value x (y + z) =
    (((binarySupport x.val) ∩ (binarySupport y.val) ∩ (binarySupport z.val)).card : ℕ)

/-- The code with a sign attached to each word, using the specified factor set. -/
def CodeLoop {C : Submodule (ZMod 2) (Fin n → ZMod 2)} (_h : IsDoublyEven C)
    (_f : CodeFactorSet C) : Type := ZMod 2 × C

namespace CodeLoop

variable {C : Submodule (ZMod 2) (Fin n → ZMod 2)} (h : IsDoublyEven C) (f : CodeFactorSet C)

include h in
private theorem two_dvd_inter (x y : C) :
    2 ∣ ((binarySupport x.val) ∩ (binarySupport y.val)).card := by
  let s := binarySupport x.val
  let t := binarySupport y.val
  have xor_spec : ∀ a b : ZMod 2, a + b = 1 ↔ (a = 1 ∧ b ≠ 1) ∨ (b = 1 ∧ a ≠ 1) := by
    decide +kernel
  have hs : binarySupport (x + y).val = (s \ t) ∪ (t \ s) := by
    ext i
    simp only [s, t, binarySupport, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_sdiff, Submodule.coe_add, Pi.add_apply, xor_spec]
  have hd : Disjoint (s \ t) (t \ s) := Finset.disjoint_left.mpr fun _ hst hts =>
    (Finset.mem_sdiff.mp hst).2 (Finset.mem_sdiff.mp hts).1
  have h₁ := Finset.card_sdiff_add_card_inter s t
  have h₂ := Finset.card_sdiff_add_card_inter t s
  rw [Finset.inter_comm t s] at h₂
  obtain ⟨a, ha⟩ := h x
  obtain ⟨b, hb⟩ := h y
  obtain ⟨c, hc⟩ := h (x + y)
  change s.card = 4 * a at ha
  change t.card = 4 * b at hb
  rw [hs, Finset.card_union_of_disjoint hd] at hc
  change 2 ∣ (s ∩ t).card
  omega

private def intersectionForm (x y z : C) : ZMod 2 := ∑ i, x.val i * y.val i * z.val i

private theorem intersectionForm_eq (x y z : C) : intersectionForm x y z =
    (((binarySupport x.val) ∩ (binarySupport y.val) ∩ (binarySupport z.val)).card : ℕ) := by
  have ht : (binarySupport x.val) ∩ (binarySupport y.val) ∩ (binarySupport z.val) =
      Finset.univ.filter (fun i => x.val i = 1 ∧ y.val i = 1 ∧ z.val i = 1) := by
    ext i
    simp only [binarySupport, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
  rw [ht, Finset.natCast_card_filter]
  have binary_mul : ∀ a b c : ZMod 2, a * b * c = (if a = 1 ∧ b = 1 ∧ c = 1 then 1 else 0) := by
    decide +kernel
  exact Finset.sum_congr rfl fun i _ => binary_mul (x.val i) (y.val i) (z.val i)

include h in
private theorem intersectionForm_moufang (x y z : C) :
    intersectionForm x y (z + x) = intersectionForm y z x := by
  have hrep : intersectionForm x y x = 0 := by
    rw [intersectionForm_eq, Finset.inter_right_comm, Finset.inter_self, ZMod.natCast_eq_zero_iff]
    exact two_dvd_inter h x y
  have hadd : intersectionForm x y (z + x) = intersectionForm x y z + intersectionForm x y x := by
    simp only [intersectionForm, Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [hadd, hrep, add_zero]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).trans (mul_comm _ _)

private theorem factor_associator (x y z : C) :
    f.value x y + f.value (x + y) z - f.value y z - f.value x (y + z) = intersectionForm x y z := by
  have neg_eq : ∀ a : ZMod 2, -a = a := by decide +kernel
  simpa only [sub_eq_add_neg, neg_eq, intersectionForm_eq] using f.associator x y z

private def mul (a b : ZMod 2 × C) : ZMod 2 × C :=
  (a.1 + b.1 + f.value a.2 b.2, a.2 + b.2)

private def ldiv (a b : ZMod 2 × C) : ZMod 2 × C :=
  (b.1 - a.1 - f.value a.2 (b.2 - a.2), b.2 - a.2)

private def rdiv (a b : ZMod 2 × C) : ZMod 2 × C :=
  (a.1 - b.1 - f.value (a.2 - b.2) b.2, a.2 - b.2)

instance : Loop (CodeLoop h f) where
  mul := mul f
  ldiv := ldiv f
  rdiv := rdiv f
  one := (0, 0)
  mul_ldiv a b := by
    change mul f a (ldiv f a b) = b
    apply Prod.ext <;> dsimp [mul, ldiv] <;> abel
  ldiv_mul a b := by
    change ldiv f a (mul f a b) = b
    have hx : a.2 + b.2 - a.2 = b.2 := by abel
    apply Prod.ext <;> dsimp [mul, ldiv] <;> rw [hx]
    abel
  rdiv_mul a b := by
    change mul f (rdiv f a b) b = a
    apply Prod.ext <;> dsimp [mul, rdiv] <;> abel
  mul_rdiv a b := by
    change rdiv f (mul f a b) b = a
    have hx : a.2 + b.2 - b.2 = a.2 := by abel
    apply Prod.ext <;> dsimp [mul, rdiv] <;> rw [hx]
    abel
  one_mul a := by
    change mul f (0, 0) a = a
    exact Prod.ext (by simp [mul, f.zero_left]) (by simp [mul])
  mul_one a := by
    change mul f a (0, 0) = a
    exact Prod.ext (by simp [mul, f.zero_right]) (by simp [mul])

/-- A code loop satisfies the middle Moufang identity. -/
instance : IsMoufangLoop (CodeLoop h f) where
  moufang a b c := by
    change mul f (mul f a b) (mul f c a) = mul f a (mul f (mul f b c) a)
    apply Prod.ext
    · have h₁ := factor_associator f a.2 b.2 (c.2 + a.2)
      have h₂ := factor_associator f b.2 c.2 a.2
      rw [intersectionForm_moufang h] at h₁
      dsimp only [mul]
      rw [← add_assoc b.2 c.2 a.2] at h₁
      linear_combination (norm := abel) h₁ - h₂
    · dsimp only [mul]
      abel

end CodeLoop

end OpenTanuki.Structures
