import Catalogue.CodeLoops
import Catalogue.Properties.Support.LoopsQuasigroups
import Catalogue.Support.CodeLoops

/-! The properties of the code loops `L(C)` that the record O000604 asserts.

* `L(C)` is a Moufang loop for every doubly even binary code `C` and factor set `f`
  (`isMoufangLoop`), by the framework's proof from the associator condition on `f`.
* The elements `(0, x)`, `(0, y)`, `(0, z)` associate exactly when `f(x, y) + f(x + y, z)` and
  `f(y, z) + f(x, y + z)` agree, which by the associator condition happens exactly when
  `|x ∩ y ∩ z|` is even. So `L(C)` is associative exactly when every three codewords meet in an
  even number of coordinates (`isAssociative_iff`), and not associative when some three codewords
  meet in an odd number of coordinates (`not_isAssociative`).
* Likewise `(0, x)` and `(0, y)` commute exactly when `f(x, y) = f(y, x)`, which by the commutator
  condition happens exactly when `|x ∩ y| / 2` is even. So `L(C)` is commutative exactly when
  `|x ∩ y| / 2` is even for all codewords (`isCommutative_iff`), and not commutative when some two
  codewords meet in a number of coordinates congruent to two modulo four (`not_isCommutative`).
* `L(C)` is diassociative (`isDiassociative`): two elements `(s, a)` and `(t, b)` lie in the subloop
  of the elements `(r, αa + βb)`, and any three words `u, v, w` in the span of `a` and `b` meet in an
  even number of coordinates, because `Σ_c u_c v_c w_c` is a combination of `|a|`, `|b|`, and
  `|a ∩ b|`, which are even in a doubly even code (`tripleForm_span_eq_zero`). -/

namespace Catalogue

open OpenTanuki Structures Properties

namespace CodeLoops

variable {n : ℕ} {C : Submodule (ZMod 2) (Fin n → ZMod 2)} (h : IsDoublyEven C) (f : CodeFactorSet C)

/-- The element `(s, x)` of `L(C)` with sign `s ∈ 𝔽₂` and codeword `x ∈ C`. -/
def mk (s : ZMod 2) (x : C) : CodeLoops h f :=
  (s, x)

/-- Every element of `L(C)` is `(s, x)` for a sign `s` and a codeword `x`. -/
theorem exists_mk (a : CodeLoops h f) : ∃ s x, a = mk h f s x :=
  ⟨Prod.fst (α := ZMod 2) (β := C) a, Prod.snd (α := ZMod 2) (β := C) a, rfl⟩

/-- Two elements `(s, x)` and `(t, y)` are equal exactly when `s = t` and `x = y`. -/
theorem mk_eq_mk {s t : ZMod 2} {x y : C} : mk h f s x = mk h f t y ↔ s = t ∧ x = y :=
  Prod.mk.injEq s x t y ▸ Iff.rfl

/-- The product `(s, x)(t, y) = (s + t + f(x, y), x + y)`. -/
theorem mk_mul_mk (s t : ZMod 2) (x y : C) :
    mk h f s x * mk h f t y = mk h f (s + t + f.value x y) (x + y) :=
  rfl

/-- The code loop `L(C)` of every doubly even binary code `C` with a factor set `f` is a Moufang
loop: `(xy)(zx) = x((yz)x)` for all `x, y, z ∈ L(C)`. -/
theorem isMoufangLoop : IsMoufangLoop (CodeLoops h f) :=
  inferInstance

/-- In `𝔽₂`, `a + b = c + d` exactly when `a + b + c + d = 0`. -/
private theorem add_eq_add_iff (a b c d : ZMod 2) : a + b = c + d ↔ a + b + c + d = 0 := by
  revert a b c d
  decide

/-- In `𝔽₂`, the image of a natural number `m` is `0` exactly when `m` is even. -/
private theorem natCast_eq_zero_iff (m : ℕ) : (m : ZMod 2) = 0 ↔ 2 ∣ m :=
  ZMod.natCast_eq_zero_iff m 2

/-- In `𝔽₂`, `a + a = 0`. -/
private theorem add_self_eq_zero' (a : ZMod 2) : a + a = 0 := by
  revert a
  decide

/-- In `𝔽₂`, `a + b = 0` implies `a = b`. -/
private theorem eq_of_add_eq_zero' (a b : ZMod 2) : a + b = 0 → a = b := by
  revert a b
  decide

/-- The defect `f(x, y) + f(x + y, z) - f(y, z) - f(x, y + z)` of associativity vanishes exactly when
the codewords `x, y, z` meet in an even number of coordinates. -/
private theorem assoc_iff (x y z : C) :
    f.value x y + f.value (x + y) z = f.value y z + f.value x (y + z) ↔
      2 ∣ ((binarySupport x.val) ∩ (binarySupport y.val) ∩ (binarySupport z.val)).card := by
  rw [add_eq_add_iff, ← natCast_eq_zero_iff, ← f.associator x y z]

/-- The code loop `L(C)` is associative exactly when every three codewords of `C` meet in an even
number of coordinates. -/
theorem isAssociative_iff : Properties.IsAssociative (CodeLoops h f) ↔
    ∀ x y z : C, 2 ∣ ((binarySupport x.val) ∩ (binarySupport y.val) ∩ (binarySupport z.val)).card := by
  constructor
  · intro ha x y z
    have hxyz := Properties.isAssociative_iff.1 ha (mk h f 0 x) (mk h f 0 y) (mk h f 0 z)
    simp only [mk_mul_mk, mk_eq_mk, zero_add, add_assoc, and_true] at hxyz
    exact (assoc_iff f x y z).1 hxyz
  · intro hc
    rw [Properties.isAssociative_iff]
    intro a b c
    obtain ⟨s, x, rfl⟩ := exists_mk h f a
    obtain ⟨t, y, rfl⟩ := exists_mk h f b
    obtain ⟨r, z, rfl⟩ := exists_mk h f c
    simp only [mk_mul_mk, mk_eq_mk, add_assoc, and_true]
    have hf := (assoc_iff f x y z).2 (hc x y z)
    linear_combination hf

/-- The code loop `L(C)` is not associative when some three codewords of `C` meet in an odd number
of coordinates. -/
theorem not_isAssociative (hC : ∃ x y z : C,
    ¬2 ∣ ((binarySupport x.val) ∩ (binarySupport y.val) ∩ (binarySupport z.val)).card) :
    ¬Properties.IsAssociative (CodeLoops h f) :=
  fun ha => hC.elim fun x ⟨y, z, hxyz⟩ => hxyz ((isAssociative_iff h f).1 ha x y z)

/-- The code loop `L(C)` is commutative exactly when every two codewords `x, y` of `C` have
`|x ∩ y| / 2` even. -/
theorem isCommutative_iff : Properties.IsCommutative (CodeLoops h f) ↔
    ∀ x y : C, 2 ∣ ((binarySupport x.val) ∩ (binarySupport y.val)).card / 2 := by
  have key : ∀ x y : C, f.value x y = f.value y x ↔
      2 ∣ ((binarySupport x.val) ∩ (binarySupport y.val)).card / 2 := fun x y => by
    rw [← natCast_eq_zero_iff, ← f.commutator x y]
    constructor
    · intro hxy
      rw [hxy]
      exact add_self_eq_zero' _
    · exact eq_of_add_eq_zero' _ _
  constructor
  · intro hc x y
    have hxy := Properties.isCommutative_iff.1 hc (mk h f 0 x) (mk h f 0 y)
    simp only [mk_mul_mk, mk_eq_mk, zero_add, add_comm x y, and_true] at hxy
    exact (key x y).1 hxy
  · intro hc
    rw [Properties.isCommutative_iff]
    intro a b
    obtain ⟨s, x, rfl⟩ := exists_mk h f a
    obtain ⟨t, y, rfl⟩ := exists_mk h f b
    simp only [mk_mul_mk, mk_eq_mk, add_comm x y, and_true, (key x y).2 (hc x y)]
    ring

/-- The code loop `L(C)` is not commutative when some two codewords of `C` meet in a number of
coordinates congruent to two modulo four. -/
theorem not_isCommutative (hC : ∃ x y : C,
    ((binarySupport x.val) ∩ (binarySupport y.val)).card % 4 = 2) :
    ¬Properties.IsCommutative (CodeLoops h f) := by
  intro hc
  obtain ⟨x, y, hxy⟩ := hC
  have := (isCommutative_iff h f).1 hc x y
  omega

include h in
/-- In a doubly even code, any two codewords meet in an even number of coordinates. -/
theorem two_dvd_card_inter (x y : C) :
    2 ∣ ((binarySupport x.val) ∩ (binarySupport y.val)).card := by
  have key := card_add_add_two_mul x.val y.val
  obtain ⟨a, ha⟩ := h x
  obtain ⟨b, hb⟩ := h y
  obtain ⟨c, hc⟩ := h (x + y)
  change (binarySupport (x.val + y.val)).card = 4 * c at hc
  omega

/-- In `𝔽₂`, a product of three combinations `αx + βy` is a combination of `x`, `y`, and `xy`. -/
private theorem triple_comb (α β γ δ ε ζ x y : ZMod 2) :
    (α * x + β * y) * (γ * x + δ * y) * (ε * x + ζ * y) =
      α * γ * ε * x + β * δ * ζ * y +
        ((α + β) * (γ + δ) * (ε + ζ) - α * γ * ε - β * δ * ζ) * (x * y) := by
  revert α β γ δ ε ζ x y
  decide

/-- In `𝔽₂`, `x · x = x`. -/
private theorem mul_self_two (x : ZMod 2) : x * x = x := by
  revert x
  decide

include h in
/-- Three words `u, v, w` in the span of codewords `a, b` of a doubly even code have
`Σ_c u_c v_c w_c = 0` in `𝔽₂`, that is, they meet in an even number of coordinates. -/
theorem tripleForm_span_eq_zero (a b : C) (α β γ δ ε ζ : ZMod 2) :
    tripleForm (α • a.val + β • b.val) (γ • a.val + δ • b.val) (ε • a.val + ζ • b.val) = 0 := by
  have ha : tripleForm a.val a.val a.val = 0 := by
    rw [← card_inter_inter_cast, Finset.inter_self, Finset.inter_self, ZMod.natCast_eq_zero_iff]
    obtain ⟨k, hk⟩ := h a
    exact ⟨2 * k, by omega⟩
  have hb : tripleForm b.val b.val b.val = 0 := by
    rw [← card_inter_inter_cast, Finset.inter_self, Finset.inter_self, ZMod.natCast_eq_zero_iff]
    obtain ⟨k, hk⟩ := h b
    exact ⟨2 * k, by omega⟩
  have hab : tripleForm a.val a.val b.val = 0 := by
    rw [← card_inter_inter_cast, Finset.inter_self, ZMod.natCast_eq_zero_iff]
    exact two_dvd_card_inter h a b
  simp only [tripleForm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_self_two] at ha hb hab ⊢
  simp only [triple_comb, Finset.sum_add_distrib, ← Finset.mul_sum, ha, hb, hab, mul_zero, add_zero]

/-- Three elements of `L(C)` associate when their codewords meet in an even number of
coordinates. -/
theorem mul_assoc_of_two_dvd (p q r : CodeLoops h f) (hpqr : 2 ∣
    ((binarySupport (Prod.snd (α := ZMod 2) (β := C) p).val) ∩
      (binarySupport (Prod.snd (α := ZMod 2) (β := C) q).val) ∩
      (binarySupport (Prod.snd (α := ZMod 2) (β := C) r).val)).card) :
    p * q * r = p * (q * r) := by
  obtain ⟨s, x, rfl⟩ := exists_mk h f p
  obtain ⟨t, y, rfl⟩ := exists_mk h f q
  obtain ⟨u, z, rfl⟩ := exists_mk h f r
  simp only [mk_mul_mk, mk_eq_mk, add_assoc, and_true]
  have hf := (assoc_iff f x y z).2 hpqr
  linear_combination hf

/-- The codewords `αa + βb` in the span of two codewords `a, b`. -/
def spanPair (a b : C) : Set C :=
  {x | ∃ α β : ZMod 2, x.val = α • a.val + β • b.val}

/-- The elements `(r, x)` of `L(C)` with `x` in the span of `a` and `b` form a subloop. -/
def pairSubloop (a b : C) : Subloop (CodeLoops h f) where
  carrier := {p | Prod.snd (α := ZMod 2) (β := C) p ∈ spanPair a b}
  mul_mem' := by
    rintro p q ⟨α, β, hp⟩ ⟨γ, δ, hq⟩
    refine ⟨α + γ, β + δ, ?_⟩
    change (Prod.snd (α := ZMod 2) (β := C) p).val + (Prod.snd (α := ZMod 2) (β := C) q).val = _
    rw [hp, hq]
    module
  ldiv_mem' := by
    rintro p q ⟨α, β, hp⟩ ⟨γ, δ, hq⟩
    refine ⟨γ - α, δ - β, ?_⟩
    change (Prod.snd (α := ZMod 2) (β := C) q).val - (Prod.snd (α := ZMod 2) (β := C) p).val = _
    rw [hp, hq]
    module
  rdiv_mem' := by
    rintro p q ⟨α, β, hp⟩ ⟨γ, δ, hq⟩
    refine ⟨α - γ, β - δ, ?_⟩
    change (Prod.snd (α := ZMod 2) (β := C) p).val - (Prod.snd (α := ZMod 2) (β := C) q).val = _
    rw [hp, hq]
    module
  one_mem' := ⟨0, 0, by
    change ((0 : C) : Fin n → ZMod 2) = _
    simp⟩

/-- The code loop `L(C)` of every doubly even binary code `C` with a factor set `f` is
diassociative: any two elements generate an associative subloop. -/
theorem isDiassociative : IsDiassociative (CodeLoops h f) := by
  refine isDiassociative_of_subloop fun p q => ?_
  obtain ⟨s, a, rfl⟩ := exists_mk h f p
  obtain ⟨t, b, rfl⟩ := exists_mk h f q
  refine ⟨pairSubloop h f a b, ⟨1, 0, by simp [mk]⟩, ⟨0, 1, by simp [mk]⟩, ?_⟩
  rintro x ⟨α, β, hx⟩ y ⟨γ, δ, hy⟩ z ⟨ε, ζ, hz⟩
  apply mul_assoc_of_two_dvd
  rw [← ZMod.natCast_eq_zero_iff, card_inter_inter_cast, hx, hy, hz]
  exact tripleForm_span_eq_zero h a b α β γ δ ε ζ

end CodeLoops

end Catalogue
