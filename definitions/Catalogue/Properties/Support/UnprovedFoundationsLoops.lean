import Catalogue.SteinerLoops
import Catalogue.Properties.Loops
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Loops: the associative Steiner loops.

* `IsProjectiveSteinerTable t`: the Steiner triple system of the table `t` is the system of points
  and lines of a projective space over `𝔽₂`, the nonzero vectors of `𝔽₂ᵐ` with the lines
  `{x, y, x + y}`.
* `isProjectiveSteinerTable_of_isAssociative`: an associative Steiner loop is an elementary abelian
  `2`-group, a vector space over `𝔽₂` whose nonzero vectors are the points, so its system is
  projective.
* `isSimpleLoop_of_innerTree`: a finite loop is simple when the elements other than the identity
  form one tree under the generators `x ↦ (ab)∖(a(bx))` and `x ↦ (ba)∖((bx)a)` of the inner mapping
  group, since a normal subloop contains an element exactly when it contains its images. -/

namespace Catalogue.Properties

open OpenTanuki.Structures

universe u

/-! ### Projective Steiner triple systems -/

section SteinerBasics

variable {n : ℕ} (t : SteinerTable n)

/-- The identity of the Steiner loop of `t`. -/
def steinerE : SteinerLoop t := (none : Option (Fin n))

/-- The point with the label `p` of the Steiner loop of `t`. -/
def steinerPt (p : Fin n) : SteinerLoop t := (some p : Option (Fin n))

theorem steinerE_eq_one : steinerE t = 1 := rfl

theorem steinerLoop_cases (x : SteinerLoop t) : x = steinerE t ∨ ∃ p, x = steinerPt t p := by
  change Option (Fin n) at x
  cases x with
  | none => exact Or.inl rfl
  | some p => exact Or.inr ⟨p, rfl⟩

theorem steinerPt_mul_steinerPt (p q : Fin n) :
    steinerPt t p * steinerPt t q = if p = q then steinerE t else steinerPt t (t.table.get p q) :=
  rfl

theorem steinerLoop_mul_comm (x y : SteinerLoop t) : x * y = y * x := by
  rcases steinerLoop_cases t x with rfl | ⟨p, rfl⟩
  · rw [steinerE_eq_one, one_mul, mul_one]
  rcases steinerLoop_cases t y with rfl | ⟨q, rfl⟩
  · rw [steinerE_eq_one, one_mul, mul_one]
  rw [steinerPt_mul_steinerPt, steinerPt_mul_steinerPt, t.commutative p q]
  by_cases hpq : p = q
  · subst hpq
    rfl
  · simp only [hpq, Ne.symm hpq, ite_false]

theorem steinerLoop_mul_self (x : SteinerLoop t) : x * x = 1 := by
  rcases steinerLoop_cases t x with rfl | ⟨p, rfl⟩
  · rw [steinerE_eq_one, mul_one]
  · rw [steinerPt_mul_steinerPt, ite_eq_left rfl, steinerE_eq_one]

end SteinerBasics

/-- The Steiner triple system of a table `t` on `n` points is the system of points and lines of a
projective space over `𝔽₂` when, for some `m`, a bijection of the points onto the nonzero vectors of
`𝔽₂ᵐ` carries the block `{a, b, ab}` of two distinct points to the line `{x, y, x + y}`. -/
def IsProjectiveSteinerTable {n : ℕ} (t : SteinerTable n) : Prop :=
  ∃ m : ℕ, ∃ e : Fin n ≃ {x : Fin m → ZMod 2 // x ≠ 0},
    ∀ a b, a ≠ b → (e (t.table.get a b) : Fin m → ZMod 2) = e a + e b

/-- Let `t` be a Steiner table whose Steiner loop `L(S)` is associative. Then the Steiner triple
system of `t` is the system of points and lines of a projective space over `𝔽₂`: the loop is an
elementary abelian `2`-group, a vector space `𝔽₂ᵐ` whose nonzero vectors are the points, and the
product `ab` of distinct points is their sum. -/
theorem isProjectiveSteinerTable_of_isAssociative {n : ℕ} (t : SteinerTable n)
    (h : IsAssociative (Catalogue.SteinerLoops t)) : IsProjectiveSteinerTable t := by
  classical
  let W := Catalogue.SteinerLoops t
  have hsq : ∀ x : W, x * x = 1 := steinerLoop_mul_self t
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let iZ : Zero W := ⟨1⟩
  let iA : Add W := ⟨fun x y => x * y⟩
  let iN : Neg W := ⟨fun x => x⟩
  let G : AddCommGroup W :=
    { add_assoc := fun x y z => h.assoc x y z
      zero_add := one_mul
      add_zero := mul_one
      neg_add_cancel := hsq
      add_comm := steinerLoop_mul_comm t
      nsmul := nsmulRec
      zsmul := zsmulRec }
  let M : Module (ZMod 2) W := AddCommGroup.zmodModule (n := 2) fun x => by
    rw [two_nsmul]
    exact hsq x
  have : Module.Free (ZMod 2) W := Module.Free.of_divisionRing (ZMod 2) W
  have : Module.Finite (ZMod 2) W := Module.Finite.of_finite
  let b := Module.finBasis (ZMod 2) W
  let φ := b.equivFun
  have hzero : (0 : W) = steinerE t := rfl
  have hne : ∀ p : Fin n, φ (steinerPt t p) ≠ 0 := fun p h0 => by
    have h1 : steinerPt t p = 0 := φ.injective (h0.trans φ.map_zero.symm)
    exact Option.some_ne_none p h1
  let f : Fin n → {x : Fin (Module.finrank (ZMod 2) W) → ZMod 2 // x ≠ 0} := fun p =>
    ⟨φ (steinerPt t p), hne p⟩
  have hf : Function.Bijective f := by
    refine ⟨fun p q hpq => ?_, fun x => ?_⟩
    · have := φ.injective (congrArg Subtype.val hpq)
      exact Option.some_injective _ this
    · rcases steinerLoop_cases t (φ.symm x) with hx | ⟨p, hx⟩
      · exact absurd (by rw [← φ.apply_symm_apply x, hx, ← hzero, map_zero]) x.2
      · refine ⟨p, Subtype.ext ?_⟩
        change φ (steinerPt t p) = (x : Fin (Module.finrank (ZMod 2) W) → ZMod 2)
        rw [← hx, φ.apply_symm_apply]
  refine ⟨Module.finrank (ZMod 2) W, Equiv.ofBijective f hf, fun a c hac => ?_⟩
  change φ (steinerPt t (t.table.get a c)) =
    φ (steinerPt t a) + φ (steinerPt t c)
  rw [← map_add]
  congr 1
  change steinerPt t (t.table.get a c) =
    steinerPt t a * steinerPt t c
  rw [steinerPt_mul_steinerPt, ite_eq_right hac]

/-! ### Simple loops -/

section Simple

variable {L : Type*} [Loop L]

/-- Let `S` be a normal subloop of a loop `L`, and let `a, b, x ∈ L`. Then `(ab)∖(a(bx)) ∈ S` and
`(ba)∖((bx)a) ∈ S` each hold exactly when `x ∈ S`. -/
theorem Subloop.Normal.mem_normalizeTranslation_iff {S : Subloop L} (hS : S.Normal) (a b x : L) :
    (Loop.normalizeTranslation (Quasigroup.mulLeft a) b x ∈ S ↔ x ∈ S) ∧
      (Loop.normalizeTranslation (Quasigroup.mulRight a) b x ∈ S ↔ x ∈ S) :=
  (Subloop.normal_iff_normalized_translations S).mp hS a b x

/-- Let `L` be a nontrivial loop, let `g ∈ L`, and let every element `y ∉ {1, g}` have a
parent `p(y) ≠ 1` of smaller depth with `y = (ab)∖(a(b p(y)))` or `y = (ba)∖((b p(y))a)` for some
`a, b ∈ L`. Then `L` is simple: a normal subloop containing an element other than `1` contains `g`,
and then every element. -/
theorem isSimpleLoop_of_innerTree [Nontrivial L] (g : L) (parent : L → L)
    (kind : L → Bool) (pa pb : L → L) (depth : L → ℕ)
    (h : ∀ y, y ≠ 1 → y ≠ g → parent y ≠ 1 ∧ depth (parent y) < depth y ∧
      y = if kind y then Loop.normalizeTranslation (Quasigroup.mulLeft (pa y)) (pb y) (parent y)
        else Loop.normalizeTranslation (Quasigroup.mulRight (pa y)) (pb y) (parent y)) :
    IsSimpleLoop L := by
  refine ⟨inferInstance, fun S hS => ?_⟩
  have key : ∀ d, ∀ y, depth y = d → y ≠ 1 → (y ∈ S ↔ g ∈ S) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
    intro y hd hy1
    by_cases hyg : y = g
    · rw [hyg]
    obtain ⟨hp1, hpd, hy⟩ := h y hy1 hyg
    have hpar := ih _ (hd ▸ hpd) (parent y) rfl hp1
    refine Iff.trans ?_ hpar
    cases hk : kind y
    · rw [hk, ite_eq_right Bool.false_ne_true] at hy
      exact (iff_of_eq (congrArg (· ∈ S) hy)).trans
        (Subloop.Normal.mem_normalizeTranslation_iff hS _ _ _).2
    · rw [hk, ite_eq_left rfl] at hy
      exact (iff_of_eq (congrArg (· ∈ S) hy)).trans
        (Subloop.Normal.mem_normalizeTranslation_iff hS _ _ _).1
  by_cases h1 : (S : Set L) = {1}
  · exact Or.inl h1
  right
  obtain ⟨x, hxS, hx1⟩ : ∃ x ∈ S, x ≠ 1 := by
    by_contra hc
    simp only [not_exists, not_and, not_not] at hc
    exact h1 (Set.ext fun y => ⟨fun hy => hc y hy, fun hy => by
      rw [Set.mem_singleton_iff.mp hy]
      exact S.one_mem'⟩)
  have hgS : g ∈ S := (key _ x rfl hx1).mp hxS
  refine Set.eq_univ_of_forall fun y => ?_
  by_cases hy : y = 1
  · rw [hy]
    exact S.one_mem'
  · exact (key _ y rfl hy).mpr hgS

end Simple

end Catalogue.Properties
