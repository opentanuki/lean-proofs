import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Int.Log
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Binary floating-point formats

A binary floating-point format with precision `p`, minimum exponent `emin`, and maximum exponent
`emax` represents the real numbers `m * 2 ^ k` with integers `m` and `k` such that `|m| < 2 ^ p`
and `emin - p + 1 ≤ k`, up to the largest finite value `Ω := (2 - 2 ^ (1 - p)) * 2 ^ emax`. The
numbers of magnitude at least `2 ^ emin` are normal, and the smaller nonzero ones are subnormal.
IEEE 754 binary32 has `p = 24`, `emin = -126`, and `emax = 127`, and binary64 has `p = 53`,
`emin = -1022`, and `emax = 1023`.

This module defines rounding to nearest with ties to even on the real numbers, `Format.round`, and
proves its basic properties:

* the standard model: a normal real `x` rounds to `x * (1 + δ)` with `|δ| ≤ u := 2 ^ (-p)`, the
  unit roundoff (`abs_round_sub_le_of_normal`);
* the absolute error of a subnormal real is at most `η := 2 ^ (emin - p)`, half the smallest
  positive subnormal (`abs_round_sub_le_of_subnormal`), so that every real has error at most
  `u * |x| + η` (`abs_round_sub_le`);
* every representable number rounds to itself (`round_of_isFloat`), the result of rounding is
  representable (`isFloat_round`), and a real of magnitude at most `Ω` rounds to magnitude at most
  `Ω`, so that rounding it does not overflow (`abs_round_le_maxFinite`);
* the sum of two representable numbers rounds with relative error at most `u`, with no absolute
  term, because a subnormal sum is exact (`abs_round_add_sub_le`);
* multiplying by a power of two commutes with rounding while both reals are normal
  (`round_two_zpow_mul`), and multiplying a representable number by a power of two is exact up to
  `η` (`abs_round_two_zpow_mul_sub_le`);
* Sterbenz's lemma: the difference of two representable numbers within a factor of two of each
  other is exact (`round_sub_of_half_le`).

Rounding is defined with an unbounded exponent range above, as IEEE 754 defines the rounded result
before overflow. A result whose rounded value exceeds `Ω` in magnitude overflows to an infinity,
which `Format.ieee` records as `none`.
-/

namespace OpenTanuki.FloatingPoint

/-! ### Rounding to an integer -/

/-- The integer nearest to `x`, choosing the even one of the two nearest integers when `x` lies
halfway between them. -/
noncomputable def roundEven (x : ℝ) : ℤ :=
  if Int.fract x < 1 / 2 then ⌊x⌋
  else if 1 / 2 < Int.fract x then ⌊x⌋ + 1
  else if Even ⌊x⌋ then ⌊x⌋ else ⌊x⌋ + 1

theorem abs_sub_roundEven_le (x : ℝ) : |x - roundEven x| ≤ 1 / 2 := by
  have h1 := Int.floor_add_fract x
  have h2 := Int.fract_nonneg x
  have h3 := Int.fract_lt_one x
  unfold roundEven
  split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

theorem roundEven_intCast (n : ℤ) : roundEven n = n := by
  simp [roundEven, Int.fract_intCast, Int.floor_intCast]

/-- Rounding to the nearest integer keeps a bound by an integer. -/
theorem abs_roundEven_le {y : ℝ} {N : ℤ} (h : |y| ≤ N) : |roundEven y| ≤ N := by
  have h1 := abs_sub_roundEven_le y
  rw [abs_le] at h h1
  have hu : (roundEven y : ℝ) < N + 1 := by linarith
  have hl : (-N : ℝ) - 1 < roundEven y := by linarith
  have hu' : roundEven y < N + 1 := by exact_mod_cast hu
  have hl' : -N - 1 < roundEven y := by exact_mod_cast hl
  rw [abs_le]; constructor <;> omega

/-! ### Powers of two -/

theorem two_zpow_le_iff_le_log {x : ℤ} {r : ℝ} (hr : 0 < r) :
    (2 : ℝ) ^ x ≤ r ↔ x ≤ Int.log 2 r := by
  have h := Int.zpow_le_iff_le_log (R := ℝ) (b := 2) (by norm_num) (x := x) hr
  simpa using h

theorem lt_two_zpow_iff_log_lt {x : ℤ} {r : ℝ} (hr : 0 < r) :
    r < (2 : ℝ) ^ x ↔ Int.log 2 r < x := by
  have h := Int.lt_zpow_iff_log_lt (R := ℝ) (b := 2) (by norm_num) (x := x) hr
  simpa using h

theorem two_zpow_log_le {r : ℝ} (hr : 0 < r) : (2 : ℝ) ^ Int.log 2 r ≤ r :=
  (two_zpow_le_iff_le_log hr).2 le_rfl

theorem lt_two_zpow_log_add_one (r : ℝ) : r < (2 : ℝ) ^ (Int.log 2 r + 1) := by
  have h := Int.lt_zpow_succ_log_self (R := ℝ) (b := 2) (by norm_num) r
  simpa using h

/-- The base-two logarithm of `2 ^ j * r` is `j` plus that of `r`. -/
theorem log_two_zpow_mul (j : ℤ) {r : ℝ} (hr : 0 < r) :
    Int.log 2 ((2 : ℝ) ^ j * r) = j + Int.log 2 r := by
  have hjr : 0 < (2 : ℝ) ^ j * r := by positivity
  apply le_antisymm
  · have h := lt_two_zpow_log_add_one r
    have h' : (2 : ℝ) ^ j * r < (2 : ℝ) ^ (j + Int.log 2 r + 1) := by
      rw [show j + Int.log 2 r + 1 = j + (Int.log 2 r + 1) by ring, zpow_add₀ two_ne_zero]
      exact mul_lt_mul_of_pos_left h (by positivity)
    have := (lt_two_zpow_iff_log_lt hjr).1 h'
    omega
  · apply (two_zpow_le_iff_le_log hjr).1
    rw [zpow_add₀ two_ne_zero]
    exact mul_le_mul_of_nonneg_left (two_zpow_log_le hr) (by positivity)

/-- An integer times a power of two with nonnegative exponent is an integer. -/
theorem intCast_mul_two_zpow_of_nonneg (m : ℤ) {j : ℤ} (hj : 0 ≤ j) :
    (m : ℝ) * (2 : ℝ) ^ j = ((m * 2 ^ j.toNat : ℤ) : ℝ) := by
  push_cast
  congr 1
  rw [← zpow_natCast, Int.toNat_of_nonneg hj]

/-! ### Formats -/

/-- A binary floating-point format: the precision `prec` counts the bits of the significand,
including the leading bit, and the exponents of normal numbers range over `emin, ..., emax`. -/
structure Format where
  /-- The number of bits of the significand. -/
  prec : ℕ
  /-- The exponent of the smallest positive normal number `2 ^ emin`. -/
  emin : ℤ
  /-- The exponent of the largest binade of finite numbers. -/
  emax : ℤ
  one_le_prec : 1 ≤ prec
  emin_le_emax : emin ≤ emax

/-- IEEE 754 binary32, the format of `float` in C. -/
def binary32 : Format := ⟨24, -126, 127, by norm_num, by norm_num⟩

/-- IEEE 754 binary64, the format of `double` in C. -/
def binary64 : Format := ⟨53, -1022, 1023, by norm_num, by norm_num⟩

namespace Format

variable (f : Format)

/-- The exponent of the binade of `x`, at least `emin`. -/
noncomputable def exponent (x : ℝ) : ℤ := max (Int.log 2 |x|) f.emin

/-- The spacing of the representable numbers near `x`. -/
noncomputable def quantum (x : ℝ) : ℝ := (2 : ℝ) ^ (f.exponent x - f.prec + 1)

/-- Rounding to the nearest representable number, with ties to even, and with no upper limit on
the exponent. -/
noncomputable def round (x : ℝ) : ℝ := roundEven (x / f.quantum x) * f.quantum x

/-- The unit roundoff `u := 2 ^ (-prec)`. -/
def unitRoundoff : ℚ := (2 : ℚ) ^ (-(f.prec : ℤ))

/-- Half the smallest positive subnormal number, `η := 2 ^ (emin - prec)`. -/
def underflowUnit : ℚ := (2 : ℚ) ^ (f.emin - f.prec)

/-- The smallest positive normal number `2 ^ emin`. -/
def minNormal : ℚ := (2 : ℚ) ^ f.emin

/-- The largest finite number `Ω := (2 - 2 ^ (1 - prec)) * 2 ^ emax`. -/
def maxFinite : ℚ := (2 - (2 : ℚ) ^ (1 - (f.prec : ℤ))) * (2 : ℚ) ^ f.emax

/-- The representable numbers, `m * 2 ^ k` with `|m| < 2 ^ prec` and `emin - prec + 1 ≤ k`,
without the upper limit `Ω`. -/
def IsFloat (x : ℝ) : Prop :=
  ∃ m k : ℤ, x = m * (2 : ℝ) ^ k ∧ |m| < 2 ^ f.prec ∧ f.emin - f.prec + 1 ≤ k

/-- The IEEE 754 result of rounding `x` to nearest with ties to even: the rounded value when it is
finite, and `none` when the operation overflows to an infinity. -/
noncomputable def ieee (x : ℝ) : Option ℝ :=
  if |f.round x| ≤ (f.maxFinite : ℝ) then some (f.round x) else none

theorem unitRoundoff_cast : (f.unitRoundoff : ℝ) = (2 : ℝ) ^ (-(f.prec : ℤ)) := by
  simp [unitRoundoff]

theorem underflowUnit_cast : (f.underflowUnit : ℝ) = (2 : ℝ) ^ (f.emin - f.prec) := by
  simp [underflowUnit]

theorem minNormal_cast : (f.minNormal : ℝ) = (2 : ℝ) ^ f.emin := by
  simp [minNormal]

theorem maxFinite_cast :
    (f.maxFinite : ℝ) = (2 - (2 : ℝ) ^ (1 - (f.prec : ℤ))) * (2 : ℝ) ^ f.emax := by
  simp [maxFinite]

theorem unitRoundoff_pos : 0 < (f.unitRoundoff : ℝ) := by
  rw [unitRoundoff_cast]; positivity

theorem underflowUnit_pos : 0 < (f.underflowUnit : ℝ) := by
  rw [underflowUnit_cast]; positivity

/-- `η = u * 2 ^ emin`. -/
theorem underflowUnit_eq : (f.underflowUnit : ℝ) = f.unitRoundoff * f.minNormal := by
  rw [underflowUnit_cast, unitRoundoff_cast, minNormal_cast, ← zpow_add₀ two_ne_zero]
  ring_nf

theorem maxFinite_eq :
    (f.maxFinite : ℝ) = ((2 : ℝ) ^ f.prec - 1) * (2 : ℝ) ^ (f.emax - f.prec + 1) := by
  rw [maxFinite_cast]
  have h1 : (2 : ℝ) ^ (1 - (f.prec : ℤ)) * (2 : ℝ) ^ (f.prec : ℤ) = 2 := by
    rw [← zpow_add₀ two_ne_zero]; norm_num
  have h2 : (2 : ℝ) ^ (f.emax - f.prec + 1) * (2 : ℝ) ^ (f.prec : ℤ) = 2 * 2 ^ f.emax := by
    rw [← zpow_add₀ two_ne_zero, show f.emax - f.prec + 1 + f.prec = 1 + f.emax by ring,
      zpow_add₀ two_ne_zero]; norm_num
  have hp : (0 : ℝ) < (2 : ℝ) ^ (f.prec : ℤ) := by positivity
  rw [← zpow_natCast]
  apply mul_right_cancel₀ hp.ne'
  linear_combination -(2 : ℝ) ^ f.emax * h1 - ((2 : ℝ) ^ (f.prec : ℤ) - 1) * h2

theorem two_zpow_emax_le_maxFinite : (2 : ℝ) ^ f.emax ≤ f.maxFinite := by
  rw [maxFinite_cast]
  have h : (2 : ℝ) ^ (1 - (f.prec : ℤ)) ≤ 1 := by
    apply zpow_le_one_of_nonpos₀ (by norm_num)
    have := f.one_le_prec; omega
  have : (0 : ℝ) < 2 ^ f.emax := by positivity
  nlinarith

theorem two_zpow_le_maxFinite {e : ℤ} (he : e ≤ f.emax) : (2 : ℝ) ^ e ≤ f.maxFinite :=
  le_trans (zpow_le_zpow_right₀ (by norm_num) he) f.two_zpow_emax_le_maxFinite

theorem maxFinite_lt : (f.maxFinite : ℝ) < (2 : ℝ) ^ (f.emax + 1) := by
  rw [maxFinite_cast, zpow_add₀ two_ne_zero]
  have : (0 : ℝ) < 2 ^ (1 - (f.prec : ℤ)) := by positivity
  have : (0 : ℝ) < 2 ^ f.emax := by positivity
  norm_num
  nlinarith

theorem quantum_pos (x : ℝ) : 0 < f.quantum x := by
  unfold quantum; positivity

theorem roundEven_zero : roundEven 0 = 0 := by
  simpa using roundEven_intCast 0

theorem round_zero : f.round 0 = 0 := by
  simp [round, roundEven_zero]

/-- Rounding changes `x` by at most half the spacing of the representable numbers near `x`. -/
theorem abs_round_sub_le_half_quantum (x : ℝ) : |f.round x - x| ≤ f.quantum x / 2 := by
  have hq := f.quantum_pos x
  have h := abs_sub_roundEven_le (x / f.quantum x)
  have he : f.round x - x = -((x / f.quantum x - roundEven (x / f.quantum x)) * f.quantum x) := by
    unfold round; field_simp; ring
  rw [he, abs_neg, abs_mul, abs_of_pos hq]
  nlinarith

theorem exponent_of_normal {x : ℝ} (hx : (f.minNormal : ℝ) ≤ |x|) :
    f.exponent x = Int.log 2 |x| := by
  rw [minNormal_cast] at hx
  have hx0 : 0 < |x| := lt_of_lt_of_le (by positivity) hx
  have := (two_zpow_le_iff_le_log hx0).1 hx
  unfold exponent; omega

theorem exponent_of_subnormal {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < f.minNormal) :
    f.exponent x = f.emin := by
  rw [minNormal_cast] at hx
  have := (lt_two_zpow_iff_log_lt (abs_pos.2 hx0)).1 hx
  unfold exponent; omega

/-- The standard model: a normal real rounds with relative error at most `u`. -/
theorem abs_round_sub_le_of_normal {x : ℝ} (hx : (f.minNormal : ℝ) ≤ |x|) :
    |f.round x - x| ≤ f.unitRoundoff * |x| := by
  refine (f.abs_round_sub_le_half_quantum x).trans ?_
  have hx0 : 0 < |x| := lt_of_lt_of_le (by rw [minNormal_cast]; positivity) hx
  have hl := two_zpow_log_le hx0
  rw [quantum, f.exponent_of_normal hx, unitRoundoff_cast]
  have : (2 : ℝ) ^ (Int.log 2 |x| - f.prec + 1) / 2 =
      (2 : ℝ) ^ (-(f.prec : ℤ)) * 2 ^ Int.log 2 |x| := by
    rw [show Int.log 2 |x| - f.prec + 1 = (-(f.prec : ℤ) + Int.log 2 |x|) + 1 by ring,
      zpow_add_one₀ two_ne_zero, zpow_add₀ two_ne_zero]
    ring
  rw [this]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

/-- A subnormal real rounds with absolute error at most `η`. -/
theorem abs_round_sub_le_of_subnormal {x : ℝ} (hx : |x| < f.minNormal) :
    |f.round x - x| ≤ f.underflowUnit := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [round_zero, f.underflowUnit_pos.le]
  refine (f.abs_round_sub_le_half_quantum x).trans ?_
  rw [quantum, f.exponent_of_subnormal hx0 hx, underflowUnit_cast, zpow_add_one₀ two_ne_zero]
  apply le_of_eq
  ring

/-- Every real rounds with absolute error at most `u * |x| + η`. -/
theorem abs_round_sub_le (x : ℝ) :
    |f.round x - x| ≤ f.unitRoundoff * |x| + f.underflowUnit := by
  rcases le_or_gt (f.minNormal : ℝ) |x| with h | h
  · have := f.abs_round_sub_le_of_normal h
    have := f.underflowUnit_pos
    linarith
  · have := f.abs_round_sub_le_of_subnormal h
    have : 0 ≤ (f.unitRoundoff : ℝ) * |x| := mul_nonneg f.unitRoundoff_pos.le (abs_nonneg x)
    linarith

/-- The standard model with underflow: `round x = x * (1 + δ) + ε` with `|δ| ≤ u`, `|ε| ≤ η`, and
at most one of `δ` and `ε` nonzero. -/
theorem exists_round_eq (x : ℝ) : ∃ δ ε : ℝ, f.round x = x * (1 + δ) + ε ∧
    |δ| ≤ f.unitRoundoff ∧ |ε| ≤ f.underflowUnit ∧ δ * ε = 0 := by
  rcases le_or_gt (f.minNormal : ℝ) |x| with h | h
  · have hx0 : x ≠ 0 := by
      intro h0; rw [h0, abs_zero, minNormal_cast] at h
      exact absurd h (not_le.2 (by positivity))
    refine ⟨(f.round x - x) / x, 0, by field_simp; ring, ?_, by simp [f.underflowUnit_pos.le],
      by simp⟩
    rw [abs_div, div_le_iff₀ (abs_pos.2 hx0)]
    exact f.abs_round_sub_le_of_normal h
  · exact ⟨0, f.round x - x, by ring, by simp [f.unitRoundoff_pos.le],
      f.abs_round_sub_le_of_subnormal h, by simp⟩

/-! ### Representable numbers -/

theorem isFloat_zero : f.IsFloat 0 :=
  ⟨0, f.emin - f.prec + 1, by simp, by simp [pow_pos], le_rfl⟩

theorem IsFloat.neg {f : Format} {x : ℝ} (hx : f.IsFloat x) : f.IsFloat (-x) := by
  obtain ⟨m, k, rfl, hm, hk⟩ := hx
  exact ⟨-m, k, by push_cast; ring, by rwa [abs_neg], hk⟩

/-- Multiplying a representable number by a power of two with nonnegative exponent keeps it
representable. -/
theorem IsFloat.two_zpow_mul {f : Format} {x : ℝ} (hx : f.IsFloat x) {j : ℤ} (hj : 0 ≤ j) :
    f.IsFloat ((2 : ℝ) ^ j * x) := by
  obtain ⟨m, k, rfl, hm, hk⟩ := hx
  exact ⟨m, k + j, by rw [zpow_add₀ two_ne_zero]; ring, hm, by omega⟩

/-- Every representable number rounds to itself. -/
theorem round_of_isFloat {x : ℝ} (hx : f.IsFloat x) : f.round x = x := by
  obtain ⟨m, k, rfl, hm, hk⟩ := hx
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [round_zero]
  have hle : f.exponent ((m : ℝ) * 2 ^ k) - f.prec + 1 ≤ k := by
    unfold exponent
    have hpos : 0 < |(m : ℝ) * 2 ^ k| := by
      rw [abs_mul]; exact mul_pos (by exact_mod_cast abs_pos.2 hm0) (by positivity)
    have hlt : |(m : ℝ) * 2 ^ k| < (2 : ℝ) ^ (k + f.prec) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k), zpow_add₀ two_ne_zero, mul_comm,
        zpow_natCast]
      apply mul_lt_mul_of_pos_left _ (by positivity)
      exact_mod_cast hm
    have := (lt_two_zpow_iff_log_lt hpos).1 hlt
    omega
  set e := f.exponent ((m : ℝ) * 2 ^ k) - f.prec + 1 with he
  have hdiv : (m : ℝ) * 2 ^ k / f.quantum ((m : ℝ) * 2 ^ k) = ((m * 2 ^ (k - e).toNat : ℤ) : ℝ) := by
    rw [quantum, ← he, ← intCast_mul_two_zpow_of_nonneg m (by omega : 0 ≤ k - e),
      zpow_sub₀ two_ne_zero]
    field_simp
  rw [round, hdiv, roundEven_intCast, ← hdiv]
  field_simp [(f.quantum_pos _).ne']

/-- The result of rounding is representable. -/
theorem isFloat_round (x : ℝ) : f.IsFloat (f.round x) := by
  set e := f.exponent x
  have hq : f.quantum x = (2 : ℝ) ^ (e - f.prec + 1) := rfl
  have hk : f.emin - f.prec + 1 ≤ e - f.prec + 1 := by
    have : f.emin ≤ e := le_max_right _ _
    omega
  have hy : |x / f.quantum x| ≤ ((2 ^ f.prec : ℤ) : ℝ) := by
    have h1 := lt_two_zpow_log_add_one |x|
    have h2 : (2 : ℝ) ^ (Int.log 2 |x| + 1) ≤ 2 ^ (e + 1) :=
      zpow_le_zpow_right₀ (by norm_num)
        (by have : Int.log 2 |x| ≤ e := le_max_left _ _
            omega)
    rw [abs_div, abs_of_pos (f.quantum_pos x), div_le_iff₀ (f.quantum_pos x), hq]
    have : ((2 ^ f.prec : ℤ) : ℝ) * 2 ^ (e - f.prec + 1) = 2 ^ (e + 1) := by
      push_cast; rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; ring_nf
    rw [this]; linarith
  have hr := abs_roundEven_le hy
  rcases lt_or_eq_of_le hr with hlt | heq
  · exact ⟨roundEven (x / f.quantum x), e - f.prec + 1, rfl, hlt, hk⟩
  · -- the significand reached `2 ^ prec`, so the result is a power of two
    have hsign : roundEven (x / f.quantum x) = 2 ^ f.prec ∨
        roundEven (x / f.quantum x) = -2 ^ f.prec := by
      rcases abs_eq (by positivity : (0 : ℤ) ≤ 2 ^ f.prec) |>.1 heq with h | h
      · exact Or.inl h
      · exact Or.inr h
    have hp : (1 : ℤ) < 2 ^ f.prec := one_lt_pow₀ (by norm_num) (by have := f.one_le_prec; omega)
    have hpow : ((2 ^ f.prec : ℤ) : ℝ) * 2 ^ (e - f.prec + 1) = 1 * 2 ^ (e + 1) := by
      push_cast; rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; ring_nf
    rcases hsign with h | h
    · refine ⟨1, e + 1, ?_, by simpa using hp, by omega⟩
      rw [round, h, hq]; exact_mod_cast hpow
    · refine ⟨-1, e + 1, ?_, by simpa using hp, by omega⟩
      rw [round, h, hq]
      push_cast at hpow ⊢
      linear_combination -hpow

/-- A real of magnitude at most `Ω` rounds to magnitude at most `Ω`: rounding it does not
overflow. -/
theorem abs_round_le_maxFinite {x : ℝ} (hx : |x| ≤ f.maxFinite) :
    |f.round x| ≤ f.maxFinite := by
  have hΩ := f.two_zpow_emax_le_maxFinite
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [round_zero, abs_zero]; exact le_trans (by positivity) hΩ
  set e := f.exponent x with he
  have hq : f.quantum x = (2 : ℝ) ^ (e - f.prec + 1) := rfl
  have hqpos := f.quantum_pos x
  have hlog : Int.log 2 |x| ≤ f.emax := by
    have h := lt_of_le_of_lt hx f.maxFinite_lt
    have := (lt_two_zpow_iff_log_lt (abs_pos.2 hx0)).1 h
    omega
  have hemax : e ≤ f.emax := max_le hlog f.emin_le_emax
  have hround : |f.round x| = |(roundEven (x / f.quantum x) : ℝ)| * f.quantum x := by
    rw [round, abs_mul, abs_of_pos hqpos]
  rcases lt_or_eq_of_le hemax with hlt | heq
  · have hy : |x / f.quantum x| ≤ ((2 ^ f.prec : ℤ) : ℝ) := by
      have h1 := lt_two_zpow_log_add_one |x|
      have h2 : (2 : ℝ) ^ (Int.log 2 |x| + 1) ≤ 2 ^ (e + 1) :=
        zpow_le_zpow_right₀ (by norm_num)
        (by have : Int.log 2 |x| ≤ e := le_max_left _ _
            omega)
      rw [abs_div, abs_of_pos hqpos, div_le_iff₀ hqpos, hq]
      have : ((2 ^ f.prec : ℤ) : ℝ) * 2 ^ (e - f.prec + 1) = 2 ^ (e + 1) := by
        push_cast; rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; ring_nf
      rw [this]; linarith
    have hr : |(roundEven (x / f.quantum x) : ℝ)| ≤ ((2 ^ f.prec : ℤ) : ℝ) := by
      exact_mod_cast abs_roundEven_le hy
    have h3 : ((2 ^ f.prec : ℤ) : ℝ) * f.quantum x ≤ 2 ^ f.emax := by
      rw [hq]; push_cast
      rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [hround]
    calc |(roundEven (x / f.quantum x) : ℝ)| * f.quantum x
        ≤ ((2 ^ f.prec : ℤ) : ℝ) * f.quantum x := mul_le_mul_of_nonneg_right hr hqpos.le
      _ ≤ 2 ^ f.emax := h3
      _ ≤ f.maxFinite := hΩ
  · have hy : |x / f.quantum x| ≤ ((2 ^ f.prec - 1 : ℤ) : ℝ) := by
      rw [abs_div, abs_of_pos hqpos, div_le_iff₀ hqpos, hq, heq]
      push_cast
      rw [← f.maxFinite_eq]; exact hx
    have hr : |(roundEven (x / f.quantum x) : ℝ)| ≤ ((2 ^ f.prec - 1 : ℤ) : ℝ) := by
      exact_mod_cast abs_roundEven_le hy
    rw [hround, f.maxFinite_eq, hq, heq]
    have := mul_le_mul_of_nonneg_right hr hqpos.le
    rw [hq, heq] at this
    push_cast at this
    exact this

theorem ieee_eq_some {x : ℝ} (hx : |x| ≤ f.maxFinite) : f.ieee x = some (f.round x) := by
  unfold ieee
  simp [f.abs_round_le_maxFinite hx]

/-! ### Exact operations -/

/-- A representable number is an integer multiple of the spacing of the representable numbers near
it. -/
theorem IsFloat.exists_eq_int_mul_quantum {f : Format} {x : ℝ} (hx : f.IsFloat x) :
    ∃ M : ℤ, x = M * f.quantum x := by
  refine ⟨roundEven (x / f.quantum x), ?_⟩
  have := f.round_of_isFloat hx
  rw [round] at this
  exact this.symm

/-- Every representable number is an integer multiple of the smallest positive subnormal. -/
theorem IsFloat.exists_eq_int_mul {f : Format} {x : ℝ} (hx : f.IsFloat x) :
    ∃ M : ℤ, x = M * (2 : ℝ) ^ (f.emin - f.prec + 1) := by
  obtain ⟨m, k, rfl, hm, hk⟩ := hx
  refine ⟨m * 2 ^ (k - (f.emin - f.prec + 1)).toNat, ?_⟩
  rw [← intCast_mul_two_zpow_of_nonneg m (by omega), mul_assoc, ← zpow_add₀ two_ne_zero]
  congr 2
  ring

/-- An integer multiple of the smallest positive subnormal below `2 ^ emin` in magnitude is
representable. -/
theorem isFloat_of_lt_minNormal {x : ℝ} {M : ℤ} (hx : x = M * (2 : ℝ) ^ (f.emin - f.prec + 1))
    (h : |x| < f.minNormal) : f.IsFloat x := by
  refine ⟨M, f.emin - f.prec + 1, hx, ?_, le_rfl⟩
  have hK : (0 : ℝ) < 2 ^ (f.emin - f.prec + 1) := by positivity
  have hsplit : (f.minNormal : ℝ) = 2 ^ ((f.prec : ℤ) - 1) * 2 ^ (f.emin - f.prec + 1) := by
    rw [minNormal_cast, ← zpow_add₀ two_ne_zero]; ring_nf
  rw [hx, abs_mul, abs_of_pos hK, hsplit] at h
  have h1 : |(M : ℝ)| < 2 ^ ((f.prec : ℤ) - 1) := lt_of_mul_lt_mul_right h hK.le
  have h2 : (2 : ℝ) ^ ((f.prec : ℤ) - 1) ≤ 2 ^ (f.prec : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  rw [zpow_natCast] at h2
  have h3 : |(M : ℝ)| < 2 ^ f.prec := lt_of_lt_of_le h1 h2
  exact_mod_cast h3

/-- A sum of two representable numbers below `2 ^ emin` in magnitude is exact. -/
theorem round_add_of_lt_minNormal {a b : ℝ} (ha : f.IsFloat a) (hb : f.IsFloat b)
    (h : |a + b| < f.minNormal) : f.round (a + b) = a + b := by
  obtain ⟨Ma, rfl⟩ := ha.exists_eq_int_mul
  obtain ⟨Mb, rfl⟩ := hb.exists_eq_int_mul
  apply f.round_of_isFloat
  exact f.isFloat_of_lt_minNormal (M := Ma + Mb) (by push_cast; ring) h

/-- The sum of two representable numbers rounds with relative error at most `u`. -/
theorem abs_round_add_sub_le {a b : ℝ} (ha : f.IsFloat a) (hb : f.IsFloat b) :
    |f.round (a + b) - (a + b)| ≤ f.unitRoundoff * |a + b| := by
  rcases le_or_gt (f.minNormal : ℝ) |a + b| with h | h
  · exact f.abs_round_sub_le_of_normal h
  · rw [f.round_add_of_lt_minNormal ha hb h, sub_self, abs_zero]
    exact mul_nonneg f.unitRoundoff_pos.le (abs_nonneg _)

/-- The difference of two representable numbers rounds with relative error at most `u`. -/
theorem abs_round_sub_sub_le {a b : ℝ} (ha : f.IsFloat a) (hb : f.IsFloat b) :
    |f.round (a - b) - (a - b)| ≤ f.unitRoundoff * |a - b| := by
  simpa [sub_eq_add_neg] using f.abs_round_add_sub_le ha hb.neg

/-- Multiplying by a power of two commutes with rounding while `x` and `2 ^ j * x` are both
normal. -/
theorem round_two_zpow_mul (j : ℤ) {x : ℝ} (hx : (f.minNormal : ℝ) ≤ |x|)
    (hjx : (f.minNormal : ℝ) ≤ |(2 : ℝ) ^ j * x|) :
    f.round ((2 : ℝ) ^ j * x) = (2 : ℝ) ^ j * f.round x := by
  have hx0 : 0 < |x| := lt_of_lt_of_le (by rw [minNormal_cast]; positivity) hx
  have he : f.exponent ((2 : ℝ) ^ j * x) = j + f.exponent x := by
    rw [f.exponent_of_normal hjx, f.exponent_of_normal hx, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ j), log_two_zpow_mul j hx0]
  have hq : f.quantum ((2 : ℝ) ^ j * x) = (2 : ℝ) ^ j * f.quantum x := by
    rw [quantum, quantum, he, ← zpow_add₀ two_ne_zero]; ring_nf
  have hdiv : (2 : ℝ) ^ j * x / f.quantum ((2 : ℝ) ^ j * x) = x / f.quantum x := by
    rw [hq]; field_simp
  rw [round, round, hdiv, hq]; ring

/-- Multiplying a representable number by a power of two with nonnegative exponent is exact. -/
theorem round_two_zpow_mul_of_nonneg {b : ℝ} (hb : f.IsFloat b) {j : ℤ} (hj : 0 ≤ j) :
    f.round ((2 : ℝ) ^ j * b) = (2 : ℝ) ^ j * b :=
  f.round_of_isFloat (hb.two_zpow_mul hj)

/-- Multiplying a representable number by any power of two is exact up to underflow: the error is
at most `η`. -/
theorem abs_round_two_zpow_mul_sub_le {b : ℝ} (hb : f.IsFloat b) (j : ℤ) :
    |f.round ((2 : ℝ) ^ j * b) - (2 : ℝ) ^ j * b| ≤ f.underflowUnit := by
  rcases le_or_gt 0 j with hj | hj
  · rw [f.round_two_zpow_mul_of_nonneg hb hj, sub_self, abs_zero]; exact f.underflowUnit_pos.le
  rcases le_or_gt (f.minNormal : ℝ) |(2 : ℝ) ^ j * b| with h | h
  · have hle : |(2 : ℝ) ^ j * b| ≤ |b| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ j)]
      exact mul_le_of_le_one_left (abs_nonneg b) (zpow_le_one_of_nonpos₀ (by norm_num) hj.le)
    rw [f.round_two_zpow_mul j (h.trans hle) h, f.round_of_isFloat hb, sub_self, abs_zero]
    exact f.underflowUnit_pos.le
  · exact f.abs_round_sub_le_of_subnormal h

theorem exponent_mono {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) : f.exponent b ≤ f.exponent a := by
  unfold exponent
  have := Int.log_mono_right (b := 2) (r₁ := |b|) (r₂ := |a|) (abs_pos.2 hb.ne') (by
    rw [abs_of_pos hb, abs_of_pos (hb.trans_le hba)]; exact hba)
  omega

/-- The difference `a - b` of two representable numbers with `b ≤ a ≤ 2 * b` is representable. -/
theorem isFloat_sub_of_le {a b : ℝ} (ha : f.IsFloat a) (hb : f.IsFloat b) (hba : b ≤ a)
    (hab : a ≤ 2 * b) : f.IsFloat (a - b) := by
  rcases le_or_gt b 0 with hb0 | hb0
  · have : a - b = 0 := by linarith
    rw [this]; exact f.isFloat_zero
  obtain ⟨Ma, hMa⟩ := ha.exists_eq_int_mul_quantum
  obtain ⟨Mb, hMb⟩ := hb.exists_eq_int_mul_quantum
  have hmono := f.exponent_mono hb0 hba
  have hqa : f.quantum a = (2 : ℝ) ^ (f.exponent a - f.exponent b) * f.quantum b := by
    rw [quantum, quantum, ← zpow_add₀ two_ne_zero]; ring_nf
  have ha' : a = ((Ma * 2 ^ (f.exponent a - f.exponent b).toNat : ℤ) : ℝ) * f.quantum b := by
    rw [← intCast_mul_two_zpow_of_nonneg Ma (by omega), mul_assoc, ← hqa]; exact hMa
  have hN : a - b = ((Ma * 2 ^ (f.exponent a - f.exponent b).toNat - Mb : ℤ) : ℝ) *
      f.quantum b := by
    rw [Int.cast_sub, sub_mul, ← ha', ← hMb]
  generalize (Ma * 2 ^ (f.exponent a - f.exponent b).toNat - Mb : ℤ) = N at hN
  have hqb := f.quantum_pos b
  refine ⟨N, f.exponent b - f.prec + 1, hN, ?_, ?_⟩
  · have hN0 : (0 : ℝ) ≤ N * f.quantum b := by rw [← hN]; linarith
    have hN0' : (0 : ℝ) ≤ N := nonneg_of_mul_nonneg_left hN0 hqb
    have hlt : (N : ℝ) * f.quantum b < 2 ^ (f.prec : ℤ) * f.quantum b := by
      rw [← hN]
      have h1 := lt_two_zpow_log_add_one |b|
      have h2 : (2 : ℝ) ^ (Int.log 2 |b| + 1) ≤ 2 ^ (f.exponent b + 1) :=
        zpow_le_zpow_right₀ (by norm_num)
          (by have : Int.log 2 |b| ≤ f.exponent b := le_max_left _ _
              omega)
      have h3 : (2 : ℝ) ^ (f.prec : ℤ) * f.quantum b = 2 ^ (f.exponent b + 1) := by
        rw [quantum, ← zpow_add₀ two_ne_zero]; ring_nf
      rw [h3]
      rw [abs_of_pos hb0] at h1 h2
      linarith
    have := lt_of_mul_lt_mul_right hlt hqb.le
    rw [zpow_natCast] at this
    rw [abs_of_nonneg (by exact_mod_cast hN0')]
    exact_mod_cast this
  · have : f.emin ≤ f.exponent b := le_max_right _ _
    omega

/-- Sterbenz's lemma: the difference of two representable numbers `a` and `b` with
`b ≤ 2 * a` and `a ≤ 2 * b` is exact. -/
theorem round_sub_of_half_le {a b : ℝ} (ha : f.IsFloat a) (hb : f.IsFloat b) (h1 : b ≤ 2 * a)
    (h2 : a ≤ 2 * b) : f.round (a - b) = a - b := by
  apply f.round_of_isFloat
  rcases le_total b a with hba | hab
  · exact f.isFloat_sub_of_le ha hb hba h2
  · have := (f.isFloat_sub_of_le hb ha hab h1).neg
    rwa [neg_sub] at this

/-! ### Rational constants -/

/-- A computable test that a rational number is representable: its denominator is a power of two
`2 ^ b` with `emin - prec + 1 ≤ -b`, and its numerator is below `2 ^ prec` in magnitude. -/
def ratIsFloat (c : ℚ) : Bool :=
  c.den == 2 ^ Nat.log2 c.den && decide (c.num.natAbs < 2 ^ f.prec) &&
    decide (f.emin - f.prec + 1 ≤ -(Nat.log2 c.den : ℤ))

theorem isFloat_of_ratIsFloat {c : ℚ} (h : f.ratIsFloat c = true) : f.IsFloat (c : ℝ) := by
  simp only [ratIsFloat, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hden, hnum⟩, hexp⟩ := h
  refine ⟨c.num, -(Nat.log2 c.den : ℤ), ?_, ?_, hexp⟩
  · rw [zpow_neg, zpow_natCast]
    have hc : (c : ℝ) = c.num / c.den := by exact_mod_cast (Rat.num_div_den c).symm
    rw [hc]
    have : (c.den : ℝ) = 2 ^ Nat.log2 c.den := by exact_mod_cast hden
    rw [this, div_eq_mul_inv]
  · have : (c.num.natAbs : ℤ) < 2 ^ f.prec := by exact_mod_cast hnum
    rwa [Int.natCast_natAbs] at this

/-- A computable test that a rational number is `±2 ^ j`, returning `j`. -/
def ratTwoPow? (c : ℚ) : Option ℤ :=
  if c.num.natAbs == 2 ^ Nat.log2 c.num.natAbs && c.den == 2 ^ Nat.log2 c.den then
    some ((Nat.log2 c.num.natAbs : ℤ) - Nat.log2 c.den)
  else none

theorem abs_eq_of_ratTwoPow? {c : ℚ} {j : ℤ} (h : ratTwoPow? c = some j) :
    |(c : ℝ)| = (2 : ℝ) ^ j := by
  unfold ratTwoPow? at h
  split_ifs at h with hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨hnum, hden⟩ := hc
  cases h
  have hc' : (c : ℝ) = c.num / c.den := by exact_mod_cast (Rat.num_div_den c).symm
  have hnum' : |(c.num : ℝ)| = 2 ^ Nat.log2 c.num.natAbs := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast hnum
  have hden' : (c.den : ℝ) = 2 ^ Nat.log2 c.den := by exact_mod_cast hden
  rw [hc', abs_div, hnum', Nat.abs_cast, hden', zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]

end Format

theorem binary32_unitRoundoff : (binary32.unitRoundoff : ℝ) = (2 : ℝ) ^ (-24 : ℤ) := by
  rw [Format.unitRoundoff_cast]; rfl

theorem binary64_unitRoundoff : (binary64.unitRoundoff : ℝ) = (2 : ℝ) ^ (-53 : ℤ) := by
  rw [Format.unitRoundoff_cast]; rfl


end OpenTanuki.FloatingPoint
