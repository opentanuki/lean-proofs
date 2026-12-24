import OpenTanuki.Structures.LoopVarieties
import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-! Norm-one elements of an alternative ring with an involutive anti-automorphism. -/

namespace OpenTanuki.Structures

open Catalogue.Properties (IsAlternative)

variable {A : Type*} [NonAssocRing A]

private def associator (x y z : A) : A := (x * y) * z - x * (y * z)

private theorem associator_swap_left (h : IsAlternative A) (x y z : A) :
    associator x y z = -associator y x z := by
  have he := (h (x + y) z).1
  simp only [mul_add, add_mul, (h x z).1, (h y z).1] at he
  unfold associator
  linear_combination (norm := abel) -he

private theorem right_alternative_add (h : IsAlternative A) (x y z : A) :
    (x * y) * z + (x * z) * y = x * (y * z + z * y) := by
  have he := (h (y + z) x).2
  simp only [mul_add, add_mul, (h y x).2, (h z x).2] at he ⊢
  linear_combination (norm := abel) he

private theorem associator_swap_right (h : IsAlternative A) (x y z : A) :
    associator x y z = -associator x z y := by
  apply sub_eq_zero.mp
  calc
    _ = ((x * y) * z + (x * z) * y) - x * (y * z + z * y) := by
      simp only [associator, mul_add]
      abel
    _ = 0 := by rw [right_alternative_add h, sub_self]

private theorem alternative_flexible (h : IsAlternative A) (x y : A) :
    (x * y) * x = x * (y * x) := by
  suffices associator x y x = 0 by exact sub_eq_zero.mp this
  rw [associator_swap_left h, associator, (h x y).2, sub_self, neg_zero]

private theorem alternative_moufang_left (h : IsAlternative A) (x y z : A) :
    ((x * y) * x) * z = x * (y * (x * z)) := by
  apply sub_eq_zero.mp
  calc
    _ = associator (x * y) x z + associator x y (x * z) := by
      unfold associator
      abel
    _ = -associator x (x * y) z - associator x (x * z) y := by
      rw [associator_swap_left h (x * y) x z, associator_swap_right h x y (x * z)]
      abel
    _ = x * ((x * y) * z + (x * z) * y) - (((x * x) * y) * z + ((x * x) * z) * y) := by
      simp only [associator, (h x y).1, (h x z).1, mul_add]
      abel
    _ = 0 := by rw [right_alternative_add h, right_alternative_add h, (h x _).1, sub_self]

private theorem alternative_moufang (h : IsAlternative A) (x y z : A) :
    (x * y) * (z * x) = x * ((y * z) * x) := by
  apply sub_eq_zero.mp
  have hc : associator y z x = associator z x y := by
    rw [associator_swap_left h y z x, associator_swap_right h z y x, neg_neg]
  calc
    _ = associator x y (z * x) - x * associator y z x := by
      simp only [associator, mul_sub]
      abel
    _ = -associator x (z * x) y - x * associator z x y := by
      rw [associator_swap_right h x y (z * x), hc]
    _ = x * (z * (x * y)) - (x * (z * x)) * y := by
      simp only [associator, mul_sub]
      abel
    _ = 0 := by rw [← alternative_flexible h x z, alternative_moufang_left h, sub_self]

private theorem alternative_inverse_left (h : IsAlternative A) {a b : A}
    (hab : a * b = 1) (hba : b * a = 1) (x : A) : b * (a * x) = x := by
  have ha : (a * (b * b)) * a = 1 := by
    rw [alternative_flexible h, ← (h b a).1, hba, mul_one, hab]
  have hinj : Function.Injective (fun y : A => a * y) := by
    intro u v huv
    change a * u = a * v at huv
    have cancel (y : A) : a * ((b * b) * (a * y)) = y := by
      rw [← alternative_moufang_left h, ha, one_mul]
    rw [← cancel u, huv, cancel]
  apply hinj
  change a * (b * (a * x)) = a * x
  rw [← alternative_moufang_left h, hab, one_mul]

variable [StarMul A]

private theorem alternative_inverse_right (h : IsAlternative A) {a b : A}
    (hab : a * b = 1) (hba : b * a = 1) (x : A) : (x * a) * b = x := by
  apply star_injective
  simp only [star_mul]
  exact alternative_inverse_left h (by rw [← star_mul, hba, star_one])
    (by rw [← star_mul, hab, star_one]) (star x)

private theorem alternative_inverse_product (h : IsAlternative A) {a a' b b' : A}
    (haa' : a * a' = 1) (ha'a : a' * a = 1) (hbb' : b * b' = 1) (hb'b : b' * b = 1) :
    (a * b) * (b' * a') = 1 := by
  let c := (b' * a') * a'
  have hca : c * a = b' * a' := alternative_inverse_right h ha'a haa' (b' * a')
  have hbc : b * c = a' * a' := by
    rw [show c = b' * (a' * a') from (h a' b').2, alternative_inverse_left h hb'b hbb']
  rw [← hca, alternative_moufang h, hbc, alternative_inverse_right h ha'a haa', haa']

/-- Elements whose inverse on both sides is their image under the involution. -/
def NormOne (A : Type*) [NonAssocRing A] [StarMul A] :=
  {a : A // a * star a = 1 ∧ star a * a = 1}

namespace NormOne

instance : One (NormOne A) := ⟨⟨1, by simp⟩⟩

/-- The involution restricts to the norm-one elements. -/
def inv (a : NormOne A) : NormOne A :=
  ⟨star a.val, by simpa only [star_star, and_comm] using a.property⟩

private def product (h : IsAlternative A) (a b : NormOne A) : NormOne A :=
  ⟨a.val * b.val, by
    rw [star_mul]
    exact ⟨alternative_inverse_product h a.property.1 a.property.2 b.property.1 b.property.2,
      alternative_inverse_product h b.property.2 b.property.1 a.property.2 a.property.1⟩⟩

/-- The norm-one elements form a loop under the ring product, with division by the involution. -/
@[instance_reducible]
def loop (h : IsAlternative A) : Loop (NormOne A) where
  mul := product h
  one := 1
  ldiv a b := product h (inv a) b
  rdiv a b := product h a (inv b)
  one_mul a := Subtype.ext (one_mul a.val)
  mul_one a := Subtype.ext (mul_one a.val)
  mul_ldiv a b := Subtype.ext (alternative_inverse_left h a.property.2 a.property.1 b.val)
  ldiv_mul a b := Subtype.ext (alternative_inverse_left h a.property.1 a.property.2 b.val)
  rdiv_mul a b := Subtype.ext (alternative_inverse_right h b.property.2 b.property.1 a.val)
  mul_rdiv a b := Subtype.ext (alternative_inverse_right h b.property.1 b.property.2 a.val)

/-- The norm-one loop satisfies the middle Moufang identity. -/
theorem isMoufangLoop (h : IsAlternative A) : @IsMoufangLoop (NormOne A) (loop h) := by
  let _ := loop h
  exact ⟨fun x y z => Subtype.ext (alternative_moufang h x.val y.val z.val)⟩

end NormOne

end OpenTanuki.Structures
