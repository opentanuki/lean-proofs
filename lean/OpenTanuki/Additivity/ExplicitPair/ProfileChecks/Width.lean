import Mathlib.Data.List.Basic
import Mathlib.Data.Int.Order.Basic

/-!
# Profile checks: the width criterion for the attachments

Each attachment of the explicit pair has a signature matrix `V` with `t` rows and `p` columns, a
local right space `K^u` whose base has width `n`, and a row space `U ⊆ K^u` with a `κ × u` basis
matrix that varies in a family with at most `θ` parameters. At every attachment the row space is
fixed and has dimension `12`, so `κ = 12` and `θ = 0`. The three layouts are

| attachment | `p` | `n` | `t` | `u` | `κ` | `θ` |
|---|---|---|---|---|---|---|
| 0 | 12 | 12 | 107 | 46 | 12 | 0 |
| 1 | 12 | 12 | 107 | 46 | 12 | 0 |
| 2 | 13 | 12 | 126 | 45 | 12 | 0 |

For a rank `ρ` of the leakage matrix modulo `U`, put `s₀ = ρ + κ`, `A = t - ρ`, `B = u - s₀`,
`C = A - p` and `N = t + p (s₀ - 1) - 1 + θ`, all as integers, and `W = min(t, s₀)`. For a prefix
length `w` put `g₀(w) = ⌈w / (n - 1)⌉`, `g₁(w) = ⌈(w + 1) / (n - 1)⌉`, the threshold
`T(w) = p + max_{2 ≤ h ≤ w} ⌈(min(w, h (n - 1)) - κ - 2 + θ) / h⌉`, and

* `d₀(w) = C - ⌊(C - 1) / g₁(w)⌋`;
* `d₁(w) = min(C, max(d₀(w), A - T(w + 1) + 1))`;
* `E(d, w) = B C - max(0, B - g₀(w)) (C - d) + p w`.

The width criterion for `ρ` requires `C > 0`, `B ≥ 2` and `B C > N`, and a length `w` with
`κ ≤ w ≤ W` such that `E(d₀(w), w) > N` while `E(d₁(w'), w') > N` for every `κ ≤ w' < w`.
`widthCriterion_layouts` checks it for every rank `ρ ≤ 26` in each of the three layouts.
-/

namespace OpenTanuki.Additivity.ExplicitPair.ProfileCheck

/-- The data of one attachment layout: the number `p` of signature columns, the width `n` of the
base of the local right space, the first auxiliary width `t`, the local right width `u`, the size
`κ` of the basis of the row space `U`, and the number `θ` of its parameters. -/
structure Layout where
  /-- The number of signature columns. -/
  p : ℕ
  /-- The width of the base of the local right space. -/
  n : ℕ
  /-- The first auxiliary width. -/
  t : ℕ
  /-- The local right width. -/
  u : ℕ
  /-- The size of the basis of the row space `U`. -/
  κ : ℕ
  /-- The number of parameters of the row space `U`. -/
  θ : ℕ

/-- The layouts of attachments 0, 1 and 2. -/
def layouts : List Layout :=
  [⟨12, 12, 107, 46, 12, 0⟩, ⟨12, 12, 107, 46, 12, 0⟩, ⟨13, 12, 126, 45, 12, 0⟩]

/-- `⌈a / b⌉` for integers, with `b > 0`. -/
def ceilDivZ (a b : ℤ) : ℤ := -((-a) / b)

namespace Layout

variable (L : Layout) (ρ : ℕ)

/-- `s₀ = ρ + κ`. -/
def s₀ : ℕ := ρ + L.κ

/-- `A = t - ρ`. -/
def A : ℤ := (L.t : ℤ) - ρ

/-- `B = u - s₀`. -/
def B : ℤ := (L.u : ℤ) - L.s₀ ρ

/-- `C = A - p`. -/
def C : ℤ := L.A ρ - L.p

/-- `N = t + p (s₀ - 1) - 1 + θ`. -/
def N : ℤ := (L.t : ℤ) + L.p * ((L.s₀ ρ : ℤ) - 1) - 1 + L.θ

/-- The largest prefix length `W = min(t, s₀)`. -/
def W : ℕ := min L.t (L.s₀ ρ)

/-- `g₀(w) = ⌈w / (n - 1)⌉`. -/
def g₀ (w : ℕ) : ℤ := ceilDivZ w ((L.n : ℤ) - 1)

/-- `g₁(w) = ⌈(w + 1) / (n - 1)⌉`. -/
def g₁ (w : ℕ) : ℤ := ceilDivZ ((w : ℤ) + 1) ((L.n : ℤ) - 1)

/-- The threshold `T(w) = p + max_{2 ≤ h ≤ w} ⌈(min(w, h (n - 1)) - κ - 2 + θ) / h⌉`, for `w ≥ 2`. -/
def T (w : ℕ) : ℤ :=
  let g : ℕ → ℤ := fun h =>
    ceilDivZ (min (w : ℤ) (h * ((L.n : ℤ) - 1)) - L.κ - 2 + L.θ) h
  (L.p : ℤ) + ((List.range' 2 (w - 1)).map g).foldl max (g 2)

/-- `d₀(w) = C - ⌊(C - 1) / g₁(w)⌋`. -/
def d₀ (w : ℕ) : ℤ := L.C ρ - (L.C ρ - 1) / L.g₁ w

/-- `d₁(w) = min(C, max(d₀(w), A - T(w + 1) + 1))`. -/
def d₁ (w : ℕ) : ℤ := min (L.C ρ) (max (L.d₀ ρ w) (L.A ρ - L.T (w + 1) + 1))

/-- The lower bound `E(d, w) = B C - max(0, B - g₀(w)) (C - d) + p w` for the cost of a prefix of
length `w` whose unselected columns have at least `d` outside mismatches. -/
def E (d : ℤ) (w : ℕ) : ℤ :=
  L.B ρ * L.C ρ - max 0 (L.B ρ - L.g₀ w) * (L.C ρ - d) + L.p * w

/-- The width criterion for the rank `ρ`: `C > 0`, `B ≥ 2` and `B C > N`, and a length `w` with
`κ ≤ w ≤ W` such that `E(d₀(w), w) > N` and `E(d₁(w'), w') > N` for every `κ ≤ w' < w`. -/
def WidthCriterion : Prop :=
  0 < L.C ρ ∧ 2 ≤ L.B ρ ∧ L.N ρ < L.B ρ * L.C ρ ∧
    ∃ w ∈ List.range' L.κ (L.W ρ + 1 - L.κ), L.N ρ < L.E ρ (L.d₀ ρ w) w ∧
      ∀ w' ∈ List.range' L.κ (w - L.κ), L.N ρ < L.E ρ (L.d₁ ρ w') w'

instance : Decidable (L.WidthCriterion ρ) := by
  unfold WidthCriterion
  infer_instance

/-- The width criterion with the ranges of prefix lengths written as inequalities. -/
theorem widthCriterion_iff : L.WidthCriterion ρ ↔
    0 < L.C ρ ∧ 2 ≤ L.B ρ ∧ L.N ρ < L.B ρ * L.C ρ ∧
      ∃ w, L.κ ≤ w ∧ w ≤ L.W ρ ∧ L.N ρ < L.E ρ (L.d₀ ρ w) w ∧
        ∀ w', L.κ ≤ w' → w' < w → L.N ρ < L.E ρ (L.d₁ ρ w') w' := by
  unfold WidthCriterion
  simp only [List.mem_range'_1]
  constructor
  · rintro ⟨h₁, h₂, h₃, w, ⟨hw₁, hw₂⟩, h₄, h₅⟩
    exact ⟨h₁, h₂, h₃, w, hw₁, by omega, h₄, fun w' h₆ h₇ => h₅ w' ⟨h₆, by omega⟩⟩
  · rintro ⟨h₁, h₂, h₃, w, hw₁, hw₂, h₄, h₅⟩
    exact ⟨h₁, h₂, h₃, w, ⟨hw₁, by omega⟩, h₄, fun w' h₆ => h₅ w' h₆.1 (by omega)⟩

end Layout

/-- The width criterion holds for every rank `ρ ≤ 26` in each of the three layouts. -/
theorem widthCriterion_layouts : ∀ L ∈ layouts, ∀ ρ ≤ 26, L.WidthCriterion ρ := by
  decide +kernel

/-- The width criterion for attachment 0: `p = 12`, `n = 12`, `t = 107`, `u = 46`, `κ = 12` and
`θ = 0`, for every rank `ρ ≤ 26`. -/
theorem widthCriterion_attachment₀ (ρ : ℕ) (hρ : ρ ≤ 26) :
    Layout.WidthCriterion ⟨12, 12, 107, 46, 12, 0⟩ ρ :=
  widthCriterion_layouts _ (by simp [layouts]) ρ hρ

/-- The width criterion for attachment 1: `p = 12`, `n = 12`, `t = 107`, `u = 46`, `κ = 12` and
`θ = 0`, for every rank `ρ ≤ 26`. -/
theorem widthCriterion_attachment₁ (ρ : ℕ) (hρ : ρ ≤ 26) :
    Layout.WidthCriterion ⟨12, 12, 107, 46, 12, 0⟩ ρ :=
  widthCriterion_layouts _ (by simp [layouts]) ρ hρ

/-- The width criterion for attachment 2: `p = 13`, `n = 12`, `t = 126`, `u = 45`, `κ = 12` and
`θ = 0`, for every rank `ρ ≤ 26`. -/
theorem widthCriterion_attachment₂ (ρ : ℕ) (hρ : ρ ≤ 26) :
    Layout.WidthCriterion ⟨13, 12, 126, 45, 12, 0⟩ ρ :=
  widthCriterion_layouts _ (by simp [layouts]) ρ hρ

end OpenTanuki.Additivity.ExplicitPair.ProfileCheck
