import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.LinearCombination

/-! O000711 (Extraspecial groups). The extraspecial group `p^{1+2n}_±` is the set of the triples
`(a, b, c)` with `a, b ∈ 𝔽_p^n` and `c ∈ 𝔽_p`, with the product
`(a, b, c)(a', b', c') := (a + a', b + b', c + c' + a · b' + δ_±(a, b, a', b'))`, where `δ_+ := 0`,
`δ_- := a_1 a'_1 + b_1 b'_1` for `p = 2`, and for an odd prime `p` the correction `δ_-` is the carry
`1` when the representatives of `a_1` and `a'_1` in `{0, …, p - 1}` add to at least `p` and `0`
otherwise. In Lean the sign is the Boolean `minus` (`false` for `+`, `true` for `-`), the first
coordinate `a_1` is `a 0`, and `a · b'` is Mathlib's `dotProduct`. -/

namespace Catalogue

/-- The element `(a, b, c)` of the extraspecial group `p^{1+2n}_±`, with `a, b : Fin n → ZMod p` and
`c : ZMod p`; the Boolean `minus` is `false` for the sign `+` and `true` for the sign `-`. -/
@[ext]
structure ExtraspecialGroups (p n : ℕ) (minus : Bool) where
  /-- The first vector `a ∈ 𝔽_p^n`. -/
  a : Fin n → ZMod p
  /-- The second vector `b ∈ 𝔽_p^n`. -/
  b : Fin n → ZMod p
  /-- The central coordinate `c ∈ 𝔽_p`. -/
  c : ZMod p

namespace ExtraspecialGroups

variable {p n : ℕ} {minus : Bool}

/-- The carry `1` when the representatives of `u` and `v` in `{0, …, p - 1}` add to at least `p`,
and `0` otherwise. -/
def carry (p : ℕ) (u v : ZMod p) : ZMod p := if p ≤ u.val + v.val then 1 else 0

/-- The correction `δ_±(a, b, a', b')` of the central coordinate: `0` for the sign `+`, and for the
sign `-` either `a_1 a'_1 + b_1 b'_1` (for `p = 2`) or the carry of `a_1` and `a'_1` (for odd `p`). -/
def delta (p n : ℕ) (minus : Bool) (a b a' b' : Fin n → ZMod p) : ZMod p :=
  if minus then
    if h : 0 < n then
      if p = 2 then a ⟨0, h⟩ * a' ⟨0, h⟩ + b ⟨0, h⟩ * b' ⟨0, h⟩ else carry p (a ⟨0, h⟩) (a' ⟨0, h⟩)
    else 0
  else 0

/-- The carries of a sum of three digits agree. -/
theorem carry_assoc [NeZero p] (u v w : ZMod p) :
    carry p u v + carry p (u + v) w = carry p v w + carry p u (v + w) := by
  have hu := ZMod.val_lt u
  have hv := ZMod.val_lt v
  have hw := ZMod.val_lt w
  have e : ∀ x y : ZMod p, (x + y).val = if p ≤ x.val + y.val then x.val + y.val - p else x.val + y.val :=
    fun x y => by
      have hx := ZMod.val_lt x
      have hy := ZMod.val_lt y
      rw [ZMod.val_add]
      split_ifs with h
      · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
  unfold carry
  rw [e u v, e v w]
  split_ifs <;> first | omega | ring

/-- The correction `δ_±` is a `2`-cocycle on `𝔽_p^{2n}`. -/
theorem delta_cocycle [NeZero p] (a b a' b' a'' b'' : Fin n → ZMod p) :
    delta p n minus a b a' b' + delta p n minus (a + a') (b + b') a'' b'' =
      delta p n minus a' b' a'' b'' + delta p n minus a b (a' + a'') (b' + b'') := by
  unfold delta
  split_ifs with hm hn hp
  · simp only [Pi.add_apply]; ring
  · simp only [Pi.add_apply]; exact carry_assoc _ _ _
  · ring
  · ring

/-- The correction vanishes when the first argument is the identity. -/
theorem delta_zero_left [NeZero p] (a' b' : Fin n → ZMod p) : delta p n minus 0 0 a' b' = 0 := by
  unfold delta
  split_ifs with hm hn hp
  · simp
  · have := ZMod.val_lt (a' ⟨0, hn⟩)
    unfold carry
    simp only [Pi.zero_apply, ZMod.val_zero, zero_add, ite_eq_right_iff]
    intro h
    omega
  · rfl
  · rfl

/-- The product `(a, b, c)(a', b', c') := (a + a', b + b', c + c' + a · b' + δ_±(a, b, a', b'))`. -/
instance : Mul (ExtraspecialGroups p n minus) :=
  ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a ⬝ᵥ y.b + delta p n minus x.a x.b y.a y.b⟩⟩

/-- The identity `(0, 0, 0)`. -/
instance : One (ExtraspecialGroups p n minus) := ⟨⟨0, 0, 0⟩⟩

/-- The inverse `(a, b, c)⁻¹ := (-a, -b, -c + a · b - δ_±(-a, -b, a, b))`. -/
instance : Inv (ExtraspecialGroups p n minus) :=
  ⟨fun x => ⟨-x.a, -x.b, -x.c + x.a ⬝ᵥ x.b - delta p n minus (-x.a) (-x.b) x.a x.b⟩⟩

/-- The coordinates of a product. -/
theorem mul_def (x y : ExtraspecialGroups p n minus) :
    x * y = ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a ⬝ᵥ y.b + delta p n minus x.a x.b y.a y.b⟩ := rfl

/-- The extraspecial group is a group. -/
instance [NeZero p] : Group (ExtraspecialGroups p n minus) :=
  Group.ofLeftAxioms
    (fun x y z => by
      simp only [mul_def, ExtraspecialGroups.mk.injEq, add_assoc, true_and]
      rw [add_dotProduct, dotProduct_add]
      have := delta_cocycle (minus := minus) x.a x.b y.a y.b z.a z.b
      linear_combination this)
    (fun x => by
      show (⟨0 + x.a, 0 + x.b, 0 + x.c + (0 : Fin n → ZMod p) ⬝ᵥ x.b + delta p n minus 0 0 x.a x.b⟩ :
        ExtraspecialGroups p n minus) = x
      ext <;> simp [delta_zero_left])
    (fun x => by
      show (⟨-x.a + x.a, -x.b + x.b, -x.c + x.a ⬝ᵥ x.b - delta p n minus (-x.a) (-x.b) x.a x.b + x.c +
          (-x.a) ⬝ᵥ x.b + delta p n minus (-x.a) (-x.b) x.a x.b⟩ : ExtraspecialGroups p n minus) = ⟨0, 0, 0⟩
      ext <;> simp only [neg_dotProduct, Pi.add_apply, Pi.neg_apply, Pi.zero_apply] <;> ring)

/-- The extraspecial group is finite, with the triples `(a, b, c)` as its elements. -/
def equivProd : ExtraspecialGroups p n minus ≃ (Fin n → ZMod p) × (Fin n → ZMod p) × ZMod p where
  toFun x := (x.a, x.b, x.c)
  invFun q := ⟨q.1, q.2.1, q.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equality is decided coordinatewise, through the triples `(a, b, c)`. -/
instance : DecidableEq (ExtraspecialGroups p n minus) := fun x y =>
  decidable_of_iff (equivProd x = equivProd y) equivProd.injective.eq_iff

instance [NeZero p] : Fintype (ExtraspecialGroups p n minus) := Fintype.ofEquiv _ equivProd.symm

end ExtraspecialGroups

end Catalogue
