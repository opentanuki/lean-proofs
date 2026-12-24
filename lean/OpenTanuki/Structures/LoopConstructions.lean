import OpenTanuki.Structures.LoopAutomorphic
import Mathlib.Data.Quot

/-! Congruences, normal subloops and quotients, the nucleus and center, and quasigroup
isotopes. All induced operations retain their defining equations on representatives. -/

namespace OpenTanuki.Structures

open Quasigroup

variable {L : Type*} [Loop L]

/-- A loop congruence is an equivalence relation compatible with multiplication and both divisions. -/
structure LoopCon (L : Type*) [Loop L] extends Setoid L where
  mul : ∀ {a b c d : L}, r a b → r c d → r (a * c) (b * d)
  ldiv : ∀ {a b c d : L}, r a b → r c d → r (a ∖ₗ c) (b ∖ₗ d)
  rdiv : ∀ {a b c d : L}, r a b → r c d → r (a /ᵣ c) (b /ᵣ d)

namespace LoopCon

/-- The quotient of a loop by a congruence. -/
def Quotient (c : LoopCon L) : Type _ := _root_.Quotient c.toSetoid

/-- The canonical projection onto the congruence classes. -/
def mk' (c : LoopCon L) (x : L) : c.Quotient := _root_.Quotient.mk c.toSetoid x

private def liftBin (c : LoopCon L) (f : L → L → L)
    (h : ∀ {a b x y : L}, c.r a b → c.r x y → c.r (f a x) (f b y)) :
    c.Quotient → c.Quotient → c.Quotient :=
  _root_.Quotient.map₂ (sa := c.toSetoid) (sb := c.toSetoid) (sc := c.toSetoid) f
    (by intro _ _ h₁ _ _ h₂; exact h h₁ h₂)

instance (c : LoopCon L) : Loop c.Quotient where
  mul := liftBin c (· * ·) c.mul
  ldiv := liftBin c (· ∖ₗ ·) c.ldiv
  rdiv := liftBin c (· /ᵣ ·) c.rdiv
  one := c.mk' 1
  mul_ldiv := _root_.Quotient.ind₂ fun a b => congrArg c.mk' (Quasigroup.mul_ldiv a b)
  ldiv_mul := _root_.Quotient.ind₂ fun a b => congrArg c.mk' (Quasigroup.ldiv_mul a b)
  rdiv_mul := _root_.Quotient.ind₂ fun a b => congrArg c.mk' (Quasigroup.rdiv_mul a b)
  mul_rdiv := _root_.Quotient.ind₂ fun a b => congrArg c.mk' (Quasigroup.mul_rdiv a b)
  one_mul := _root_.Quotient.ind fun a => congrArg c.mk' (one_mul a)
  mul_one := _root_.Quotient.ind fun a => congrArg c.mk' (mul_one a)

/-- The quotient projection preserves multiplication. -/
def projection (c : LoopCon L) : L →ₙ* c.Quotient where
  toFun := c.mk'
  map_mul' _ _ := rfl

/-- The projection identifies elements exactly when they are congruent. -/
theorem projection_eq_iff (c : LoopCon L) (x y : L) :
    c.projection x = c.projection y ↔ c.r x y := by
  change _root_.Quotient.mk c.toSetoid x = _root_.Quotient.mk c.toSetoid y ↔ _
  exact ⟨@_root_.Quotient.exact L c.toSetoid x y, @_root_.Quotient.sound L c.toSetoid x y⟩

/-- Congruence is determined by which left divisions lie in the identity class. -/
theorem rel_iff_ldiv (c : LoopCon L) (x y : L) : c.r x y ↔ c.r (x ∖ₗ y) 1 := by
  have hx : x ∖ₗ x = 1 := by
    simpa only [mul_one] using Quasigroup.ldiv_mul x 1
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := c.ldiv (c.iseqv.refl x) (c.iseqv.symm h)
    rw [hx] at h'
    exact h'
  · have h' := c.mul (c.iseqv.refl x) h
    simpa only [Quasigroup.mul_ldiv, mul_one] using c.iseqv.symm h'

/-- The subloop of elements congruent to the identity. -/
def kernel (c : LoopCon L) : Subloop L where
  carrier := { x | c.r x 1 }
  one_mem' := c.iseqv.refl 1
  mul_mem' h k := by simpa only [Set.mem_ofPred_eq, mul_one] using c.mul h k
  ldiv_mem' h k := by
    have h1 : (1 : L) ∖ₗ 1 = 1 := by simpa only [one_mul] using Quasigroup.ldiv_mul (1 : L) 1
    simpa only [Set.mem_ofPred_eq, h1] using c.ldiv h k
  rdiv_mem' h k := by
    have h1 : (1 : L) /ᵣ 1 = 1 := by simpa only [mul_one] using Quasigroup.mul_rdiv (1 : L) 1
    simpa only [Set.mem_ofPred_eq, h1] using c.rdiv h k

end LoopCon

/-- A subloop is normal when every inner mapping preserves its membership. -/
def Subloop.Normal (S : Subloop L) : Prop :=
  ∀ g ∈ Loop.innerMappingGroup L, ∀ x : L, g x ∈ S ↔ x ∈ S

/-- Normality is equivalent to invariance under all normalized translations. -/
theorem Subloop.normal_iff_normalized_translations (S : Subloop L) :
    S.Normal ↔ ∀ a b x : L,
      (Loop.normalizeTranslation (mulLeft a) b x ∈ S ↔ x ∈ S) ∧
      (Loop.normalizeTranslation (mulRight a) b x ∈ S ↔ x ∈ S) := by
  constructor
  · intro h a b x
    have hleft : Loop.normalizeTranslation (mulLeft a) b ∈ Loop.innerMappingGroup L := by
      rw [Loop.innerMappingGroup_eq_closure_normalized]
      exact Subgroup.subset_closure (Or.inl ⟨(a, b), rfl⟩)
    have hright : Loop.normalizeTranslation (mulRight a) b ∈ Loop.innerMappingGroup L := by
      rw [Loop.innerMappingGroup_eq_closure_normalized]
      exact Subgroup.subset_closure (Or.inr ⟨(a, b), rfl⟩)
    exact ⟨h _ hleft x, h _ hright x⟩
  · intro h
    let H : Subgroup (Equiv.Perm L) :=
      { carrier := {g | ∀ x : L, g x ∈ S ↔ x ∈ S}
        one_mem' := fun _ => Iff.rfl
        mul_mem' := fun {g k} hg hk x => (hg (k x)).trans (hk x)
        inv_mem' := fun {g} hg x => by
          change g.symm x ∈ S ↔ x ∈ S
          simpa only [Equiv.apply_symm_apply] using (hg (g.symm x)).symm }
    have hH : Loop.innerMappingGroup L ≤ H := by
      rw [Loop.innerMappingGroup_eq_closure_normalized, Subgroup.closure_le]
      intro g hg
      rcases hg with ⟨⟨a, b⟩, rfl⟩ | ⟨⟨a, b⟩, rfl⟩
      · exact fun x => (h a b x).1
      · exact fun x => (h a b x).2
    exact fun _ hg => hH hg

/-- Check membership invariance under normalized translations in a finite enumeration. -/
def Subloop.checkNormal {n : ℕ} (S : Subloop L) (order : L ≃ Fin n)
    [DecidablePred fun x => x ∈ S] : Bool :=
  (List.finRange n).all fun a => (List.finRange n).all fun b => (List.finRange n).all fun c =>
    let x := order.symm c
    let left := Loop.normalizeTranslation (mulLeft (order.symm a)) (order.symm b)
    let right := Loop.normalizeTranslation (mulRight (order.symm a)) (order.symm b)
    decide ((left x ∈ S ↔ x ∈ S) ∧ (right x ∈ S ↔ x ∈ S))

/-- The finite invariance check accepts exactly the normal subloops. -/
theorem Subloop.checkNormal_iff {n : ℕ} (S : Subloop L) (order : L ≃ Fin n)
    [DecidablePred fun x => x ∈ S] : S.checkNormal order = true ↔ S.Normal := by
  simp only [checkNormal, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq,
    normal_iff_normalized_translations]
  exact ⟨fun h a b x => by simpa only [Equiv.symm_apply_apply] using h (order a) (order b) (order x),
    fun h a b c => h (order.symm a) (order.symm b) (order.symm c)⟩

/-- A loop congruence gives a normal kernel. -/
theorem LoopCon.kernel_normal (c : LoopCon L) : c.kernel.Normal := by
  let H : Subgroup (Equiv.Perm L) :=
    { carrier := {g | ∀ x y : L, c.r (g x) (g y) ↔ c.r x y}
      one_mem' := fun _ _ => Iff.rfl
      mul_mem' := fun {g k} hg hk x y => (hg (k x) (k y)).trans (hk x y)
      inv_mem' := fun {g} hg x y => by
        change c.r (g.symm x) (g.symm y) ↔ c.r x y
        simpa only [Equiv.apply_symm_apply] using (hg (g.symm x) (g.symm y)).symm }
  have hH : Loop.multiplicationGroup L ≤ H := by
    rw [Loop.multiplicationGroup, Quasigroup.multiplicationGroup, Subgroup.closure_le]
    intro g hg
    rcases hg with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · intro x y
      change c.r (a * x) (a * y) ↔ c.r x y
      exact ⟨fun h => by simpa only [ldiv_mul] using c.ldiv (c.iseqv.refl a) h,
        fun h => c.mul (c.iseqv.refl a) h⟩
    · intro x y
      change c.r (x * a) (y * a) ↔ c.r x y
      exact ⟨fun h => by simpa only [mul_rdiv] using c.rdiv h (c.iseqv.refl a),
        fun h => c.mul h (c.iseqv.refl a)⟩
  intro g hg x
  have h1 : g 1 = 1 := hg.2
  change c.r (g x) 1 ↔ c.r x 1
  simpa only [h1] using hH hg.1 x 1

/-- Left division into a normal subloop is invariant under the multiplication group. -/
theorem Subloop.normalRel_translate (S : Subloop L) (h : S.Normal) (g : Equiv.Perm L)
    (hg : g ∈ Loop.multiplicationGroup L) (x y : L) :
    (g x ∖ₗ g y) ∈ S ↔ (x ∖ₗ y) ∈ S := by
  simpa only [Loop.normalizeTranslation_apply, mul_ldiv] using
    h _ (Loop.normalizeTranslation_mem_innerMappingGroup g hg x) (x ∖ₗ y)

/-- A normal subloop determines the congruence given by membership of the left division. -/
def Subloop.normalCongruence (S : Subloop L) (h : S.Normal) : LoopCon L := by
  let rel (x y : L) := (x ∖ₗ y) ∈ S
  have left (a x y : L) : rel (a * x) (a * y) ↔ rel x y :=
    S.normalRel_translate h (mulLeft a) (Subgroup.subset_closure (Or.inl ⟨a, rfl⟩)) x y
  have right (a x y : L) : rel (x * a) (y * a) ↔ rel x y :=
    S.normalRel_translate h (mulRight a) (Subgroup.subset_closure (Or.inr ⟨a, rfl⟩)) x y
  have leftDiv (a x y : L) : rel (a ∖ₗ x) (a ∖ₗ y) ↔ rel x y := by
    simpa only [mul_ldiv] using (left a (a ∖ₗ x) (a ∖ₗ y)).symm
  have rightDiv (a x y : L) : rel (x /ᵣ a) (y /ᵣ a) ↔ rel x y := by
    simpa only [rdiv_mul] using (right a (x /ᵣ a) (y /ᵣ a)).symm
  have self (x : L) : x ∖ₗ x = 1 := by simpa only [mul_one] using ldiv_mul x (1 : L)
  have symm {x y : L} (hxy : rel x y) : rel y x := by
    apply (leftDiv x y x).mp
    change ((x ∖ₗ y) ∖ₗ (x ∖ₗ x)) ∈ S
    rw [self]
    exact S.ldiv_mem' hxy S.one_mem'
  have trans {x y z : L} (hxy : rel x y) (hyz : rel y z) : rel x z := by
    have hz : ((x ∖ₗ y) ∖ₗ (x ∖ₗ z)) ∈ S := (leftDiv x y z).mpr hyz
    have hw := S.mul_mem' hxy hz
    change (x ∖ₗ z) ∈ S.carrier
    simpa only [mul_ldiv] using hw
  refine { r := rel, iseqv := ⟨fun x => by change (x ∖ₗ x) ∈ S; rw [self]; exact S.one_mem',
      @symm, @trans⟩, mul := ?_, ldiv := ?_, rdiv := ?_ }
  · intro a b c d hab hcd
    exact trans ((right c a b).mpr hab) ((left b c d).mpr hcd)
  · intro a b c d hab hcd
    let u := a ∖ₗ d
    have hu : rel d (b * u) := by
      simpa only [u, mul_ldiv] using (right u a b).mpr hab
    have hv : rel (b ∖ₗ d) u := by
      simpa only [ldiv_mul] using (leftDiv b d (b * u)).mpr hu
    exact trans ((leftDiv a c d).mpr hcd) (symm hv)
  · intro a b c d hab hcd
    let u := b /ᵣ c
    have hu : rel b (u * d) := by
      simpa only [u, rdiv_mul] using (left u c d).mpr hcd
    have hv : rel (b /ᵣ d) u := by
      simpa only [mul_rdiv] using (rightDiv d b (u * d)).mpr hu
    exact trans ((rightDiv c a b).mpr hab) (symm hv)

/-- The normal subloop is the identity class of its congruence. -/
theorem Subloop.normalCongruence_rel_one_iff (S : Subloop L) (h : S.Normal) (x : L) :
    (S.normalCongruence h).r x 1 ↔ x ∈ S := by
  have h1 : (1 : L) ∖ₗ x = x := by simpa only [one_mul] using ldiv_mul (1 : L) x
  have he : (S.normalCongruence h).r 1 x ↔ x ∈ S := by
    change ((1 : L) ∖ₗ x) ∈ S ↔ x ∈ S
    rw [h1]
  exact ⟨fun hx => he.mp ((S.normalCongruence h).iseqv.symm hx),
    fun hx => (S.normalCongruence h).iseqv.symm (he.mpr hx)⟩

/-- The quotient loop by a normal subloop is the quotient by its congruence. -/
def Subloop.quotient (S : Subloop L) (h : S.Normal) : Type _ :=
  (S.normalCongruence h).Quotient

instance (S : Subloop L) (h : S.Normal) : Loop (S.quotient h) :=
  inferInstanceAs (Loop (S.normalCongruence h).Quotient)

/-- Projection onto the quotient of a loop by a normal subloop. -/
def Subloop.quotientProjection (S : Subloop L) (h : S.Normal) : L →ₙ* S.quotient h :=
  (S.normalCongruence h).projection

/-- Elements of the normal subloop project to the identity class, and only those elements do. -/
theorem Subloop.quotientProjection_eq_one_iff (S : Subloop L) (h : S.Normal) (x : L) :
    (S.quotientProjection h) x = 1 ↔ x ∈ S :=
  ((S.normalCongruence h).projection_eq_iff x 1).trans (S.normalCongruence_rel_one_iff h x)

private def Nuclear (a : L) : Prop :=
  (∀ x y : L, (a * x) * y = a * (x * y)) ∧
  (∀ x y : L, (x * a) * y = x * (a * y)) ∧
  (∀ x y : L, (x * y) * a = x * (y * a))

private theorem nuclear_mul {a b : L} (ha : Nuclear a) (hb : Nuclear b) : Nuclear (a * b) := by
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
  · rw [ha.1 b x, ha.1 (b * x) y, hb.1 x y, ← ha.1 b (x * y)]
  · rw [← ha.2.1 x b, hb.2.1 (x * a) y, ha.2.1 x (b * y), ← ha.1 b y]
  · rw [← hb.2.2 (x * y) a, ha.2.2 x y, hb.2.2 x (y * a), ha.2.1 y b]

private theorem nuclear_ldiv {a b : L} (ha : Nuclear a) (hb : Nuclear b) : Nuclear (a ∖ₗ b) := by
  let t := a ∖ₗ b
  have ht : a * t = b := mul_ldiv a b
  change Nuclear t
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
  · apply (mulLeft a).injective
    change a * ((t * x) * y) = a * (t * (x * y))
    rw [← ha.1 (t * x) y, ← ha.1 t x, ht, hb.1 x y, ← ha.1 t (x * y), ht]
  · let z := x /ᵣ a
    have hz : z * a = x := rdiv_mul x a
    calc
      (x * t) * y = ((z * a) * t) * y := by rw [hz]
      _ = (z * b) * y := by rw [ha.2.1 z t, ht]
      _ = z * (b * y) := hb.2.1 z y
      _ = z * (a * (t * y)) := by rw [← ha.1 t y, ht]
      _ = x * (t * y) := by rw [← ha.2.1 z (t * y), hz]
  · let z := y /ᵣ a
    have hz : z * a = y := rdiv_mul y a
    calc
      (x * y) * t = (x * (z * a)) * t := by rw [hz]
      _ = ((x * z) * a) * t := by rw [ha.2.2 x z]
      _ = (x * z) * b := by rw [ha.2.1 (x * z) t, ht]
      _ = x * (z * b) := hb.2.2 x z
      _ = x * (y * t) := by rw [← ht, ← ha.2.1 z t, hz]

private theorem nuclear_rdiv {a b : L} (ha : Nuclear a) (hb : Nuclear b) : Nuclear (a /ᵣ b) := by
  let t := a /ᵣ b
  have ht : t * b = a := rdiv_mul a b
  change Nuclear t
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
  · let z := b ∖ₗ x
    have hz : b * z = x := mul_ldiv b x
    calc
      (t * x) * y = (t * (b * z)) * y := by rw [hz]
      _ = (a * z) * y := by rw [← hb.2.1 t z, ht]
      _ = a * (z * y) := ha.1 z y
      _ = t * ((b * z) * y) := by rw [hb.1 z y, ← hb.2.1 t (z * y), ht]
      _ = t * (x * y) := by rw [hz]
  · let z := b ∖ₗ y
    have hz : b * z = y := mul_ldiv b y
    calc
      (x * t) * y = (x * t) * (b * z) := by rw [hz]
      _ = (x * a) * z := by rw [← hb.2.1 (x * t) z, hb.2.2 x t, ht]
      _ = x * (a * z) := ha.2.1 x z
      _ = x * (t * y) := by rw [← ht, hb.2.1 t z, hz]
  · apply (mulRight b).injective
    change ((x * y) * t) * b = (x * (y * t)) * b
    rw [hb.2.2 (x * y) t, hb.2.2 x (y * t), hb.2.2 y t, ht, ha.2.2 x y]

/-- The nucleus consists of the elements that associate in all three positions. -/
def Loop.nucleus (L : Type*) [Loop L] : Subloop L where
  carrier := {a | Nuclear a}
  one_mem' := ⟨fun _ _ => by simp, fun _ _ => by simp, fun _ _ => by simp⟩
  mul_mem' := nuclear_mul
  ldiv_mem' := nuclear_ldiv
  rdiv_mem' := nuclear_rdiv

/-- Nucleus membership is the conjunction of the three associativity identities. -/
theorem Loop.mem_nucleus_iff (a : L) : a ∈ nucleus L ↔
    ∀ x y : L, (a * x) * y = a * (x * y) ∧ (x * a) * y = x * (a * y) ∧
      (x * y) * a = x * (y * a) := by
  change Nuclear a ↔ _
  exact ⟨fun h x y => ⟨h.1 x y, h.2.1 x y, h.2.2 x y⟩,
    fun h => ⟨fun x y => (h x y).1, fun x y => (h x y).2.1, fun x y => (h x y).2.2⟩⟩

/-- The elements that commute with every element. -/
def Loop.commutant (L : Type*) [Loop L] : Set L := { a | ∀ x : L, a * x = x * a }

/-- The center consists of elements that commute and associate in every position. -/
def Loop.center (L : Type*) [Loop L] : Subloop L where
  carrier := (nucleus L : Set L) ∩ commutant L
  one_mem' := ⟨(nucleus L).one_mem', fun x => (one_mul x).trans (mul_one x).symm⟩
  mul_mem' {a b} ha hb := ⟨(nucleus L).mul_mem' ha.1 hb.1, fun x => by
    have hn : Nuclear a := ha.1
    change (a * b) * x = x * (a * b)
    rw [hn.1 b x, hb.2 x, ← hn.1 x b, ha.2 x, hn.2.1 x b]⟩
  ldiv_mem' {a b} ha hb := ⟨(nucleus L).ldiv_mem' ha.1 hb.1, fun x => by
    let t := a ∖ₗ b
    have ht : a * t = b := mul_ldiv a b
    have hn : Nuclear a := ha.1
    change t * x = x * t
    apply (mulLeft a).injective
    change a * (t * x) = a * (x * t)
    rw [← hn.1 t x, ht, ← hn.1 x t, ha.2 x, hn.2.1 x t, ht, hb.2 x]⟩
  rdiv_mem' {a b} ha hb := ⟨(nucleus L).rdiv_mem' ha.1 hb.1, fun x => by
    let t := a /ᵣ b
    have ht : t * b = a := rdiv_mul a b
    have hn : Nuclear b := hb.1
    change t * x = x * t
    apply (mulRight b).injective
    change (t * x) * b = (x * t) * b
    rw [hn.2.2 t x, ← hb.2 x, ← hn.2.1 t x, ht, hn.2.2 x t, ht, ha.2 x]⟩

/-- Center membership is membership in both the nucleus and the commutant. -/
theorem Loop.mem_center_iff (a : L) : a ∈ center L ↔ a ∈ nucleus L ∧ a ∈ commutant L := Iff.rfl

namespace Quasigroup

/-- A quasigroup with its product transported independently in the left, right, and output roles. -/
def Isotope {Q : Type*} [Quasigroup Q] (_a _b _c : Equiv.Perm Q) : Type _ := Q

instance {Q : Type*} [Quasigroup Q] (a b c : Equiv.Perm Q) : Quasigroup (Isotope a b c) where
  mul x y := c.symm (a x * b y)
  ldiv x z := b.symm (a x ∖ₗ c z)
  rdiv z y := a.symm (c z /ᵣ b y)
  mul_ldiv x z := by
    change c.symm (a x * b (b.symm (a x ∖ₗ c z))) = z
    simp only [Equiv.apply_symm_apply, mul_ldiv]
    exact c.symm_apply_apply (z : Q)
  ldiv_mul x y := by
    change b.symm (a x ∖ₗ c (c.symm (a x * b y))) = y
    simp only [Equiv.apply_symm_apply, ldiv_mul]
    exact b.symm_apply_apply (y : Q)
  rdiv_mul z y := by
    change c.symm (a (a.symm (c z /ᵣ b y)) * b y) = z
    simp only [Equiv.apply_symm_apply, rdiv_mul]
    exact c.symm_apply_apply (z : Q)
  mul_rdiv x y := by
    change a.symm (c (c.symm (a x * b y)) /ᵣ b y) = x
    simp only [Equiv.apply_symm_apply, mul_rdiv]
    exact a.symm_apply_apply (x : Q)

end Quasigroup

end OpenTanuki.Structures
