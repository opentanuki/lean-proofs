import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.Complex.Basic

/-! The ring `ℤ[φ]` of the golden ratio `φ = (1 + √5)/2`, the ring of integers of `ℚ(√5)`, with exact
arithmetic on pairs of integers: `a + bφ` is the pair `(a, b)`, and `φ² = φ + 1` gives
`(a + bφ)(c + dφ) = (ac + bd) + (ad + bc + bd)φ`. The ring structure is transported from the real
numbers along the injective map `a + bφ ↦ a + b · (1 + √5)/2`, injective because `φ` is
irrational, and the composite with `ℝ → ℂ` is a ring homomorphism into `ℂ` whose values are real.
The characters of the Coxeter groups `W(H_3)` and `W(H_4)` take their values in `ℤ[φ]`. -/

namespace OpenTanuki.RepresentationTheory

/-- An element `re + im · φ` of `ℤ[φ]`, where `φ = (1 + √5)/2`. -/
@[ext] structure GoldenInt where
  /-- The rational part. -/
  re : ℤ
  /-- The coefficient of `φ`. -/
  im : ℤ
deriving DecidableEq

namespace GoldenInt

instance : Zero GoldenInt := ⟨⟨0, 0⟩⟩
instance : One GoldenInt := ⟨⟨1, 0⟩⟩
instance : Add GoldenInt := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg GoldenInt := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub GoldenInt := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul GoldenInt :=
  ⟨fun x y => ⟨x.re * y.re + x.im * y.im, x.re * y.im + x.im * y.re + x.im * y.im⟩⟩
instance : SMul ℕ GoldenInt := ⟨fun n x => ⟨n * x.re, n * x.im⟩⟩
instance : SMul ℤ GoldenInt := ⟨fun n x => ⟨n * x.re, n * x.im⟩⟩
instance : NatCast GoldenInt := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast GoldenInt := ⟨fun n => ⟨n, 0⟩⟩
instance : Pow GoldenInt ℕ := ⟨fun x n => npowRec n x⟩

/-- The golden ratio `φ` as an element of `ℤ[φ]`. -/
def phi : GoldenInt := ⟨0, 1⟩

@[simp] theorem zero_re : (0 : GoldenInt).re = 0 := rfl
@[simp] theorem zero_im : (0 : GoldenInt).im = 0 := rfl
@[simp] theorem one_re : (1 : GoldenInt).re = 1 := rfl
@[simp] theorem one_im : (1 : GoldenInt).im = 0 := rfl
@[simp] theorem add_re (x y : GoldenInt) : (x + y).re = x.re + y.re := rfl
@[simp] theorem add_im (x y : GoldenInt) : (x + y).im = x.im + y.im := rfl
@[simp] theorem neg_re (x : GoldenInt) : (-x).re = -x.re := rfl
@[simp] theorem neg_im (x : GoldenInt) : (-x).im = -x.im := rfl
@[simp] theorem sub_re (x y : GoldenInt) : (x - y).re = x.re - y.re := rfl
@[simp] theorem sub_im (x y : GoldenInt) : (x - y).im = x.im - y.im := rfl
@[simp] theorem mul_re (x y : GoldenInt) : (x * y).re = x.re * y.re + x.im * y.im := rfl
@[simp] theorem mul_im (x y : GoldenInt) : (x * y).im = x.re * y.im + x.im * y.re + x.im * y.im :=
  rfl
@[simp] theorem nsmul_re (n : ℕ) (x : GoldenInt) : (n • x).re = n * x.re := rfl
@[simp] theorem nsmul_im (n : ℕ) (x : GoldenInt) : (n • x).im = n * x.im := rfl
@[simp] theorem zsmul_re (n : ℤ) (x : GoldenInt) : (n • x).re = n * x.re := rfl
@[simp] theorem zsmul_im (n : ℤ) (x : GoldenInt) : (n • x).im = n * x.im := rfl
@[simp] theorem natCast_re (n : ℕ) : (n : GoldenInt).re = n := rfl
@[simp] theorem natCast_im (n : ℕ) : (n : GoldenInt).im = 0 := rfl
@[simp] theorem intCast_re (n : ℤ) : (n : GoldenInt).re = n := rfl
@[simp] theorem intCast_im (n : ℤ) : (n : GoldenInt).im = 0 := rfl

open Real

/-- The real number `re + im · φ`. -/
noncomputable def toReal (x : GoldenInt) : ℝ := x.re + x.im * goldenRatio

theorem toReal_injective : Function.Injective toReal := by
  intro x y h
  simp only [toReal] at h
  by_cases him : x.im = y.im
  · have hre : (x.re : ℝ) = y.re := by rw [him] at h; linarith
    exact GoldenInt.ext (by exact_mod_cast hre) him
  · exfalso
    have hne : ((x.im - y.im : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr him
    have hphi : goldenRatio = ((y.re - x.re : ℤ) : ℝ) / ((x.im - y.im : ℤ) : ℝ) := by
      rw [eq_div_iff hne]
      push_cast
      linarith
    exact goldenRatio_irrational.ne_rational _ _ hphi

private theorem toReal_mul (x y : GoldenInt) : toReal (x * y) = toReal x * toReal y := by
  have h := goldenRatio_sq
  simp only [toReal, mul_re, mul_im]
  generalize goldenRatio = p at h ⊢
  push_cast
  linear_combination -(x.im : ℝ) * y.im * h

private theorem toReal_npow (x : GoldenInt) (n : ℕ) : toReal (x ^ n) = toReal x ^ n := by
  induction n with
  | zero =>
    change toReal 1 = 1
    simp [toReal]
  | succ n ih =>
    change toReal (npowRec n x * x) = _
    rw [toReal_mul, pow_succ]
    exact congrArg (· * toReal x) ih

noncomputable instance : CommRing GoldenInt :=
  toReal_injective.commRing toReal (by simp [toReal]) (by simp [toReal])
    (fun x y => by simp only [toReal, add_re, add_im]; push_cast; ring)
    toReal_mul
    (fun x => by simp only [toReal, neg_re, neg_im]; push_cast; ring)
    (fun x y => by simp only [toReal, sub_re, sub_im]; push_cast; ring)
    (fun n x => by simp only [toReal, nsmul_re, nsmul_im, nsmul_eq_mul]; push_cast; ring)
    (fun n x => by simp only [toReal, zsmul_re, zsmul_im, zsmul_eq_mul]; push_cast; ring)
    toReal_npow
    (fun n => by simp [toReal])
    (fun n => by simp [toReal])

/-- The complex embedding `a + bφ ↦ a + b(1 + √5)/2`. -/
noncomputable def toComplex : GoldenInt →+* ℂ where
  toFun x := (toReal x : ℂ)
  map_one' := by simp [toReal]
  map_mul' x y := by rw [toReal_mul, Complex.ofReal_mul]
  map_zero' := by simp [toReal]
  map_add' x y := by
    simp only [toReal, add_re, add_im]
    push_cast
    ring

/-- The complex embedding takes real values. -/
theorem star_toComplex (x : GoldenInt) : star (toComplex x) = toComplex x :=
  Complex.conj_ofReal _

end GoldenInt

end OpenTanuki.RepresentationTheory
