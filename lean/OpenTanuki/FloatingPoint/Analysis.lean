import OpenTanuki.FloatingPoint.Program
import OpenTanuki.FloatingPoint.Scale

/-! # A priori error analysis of straight-line programs

This module bounds the error of the floating-point evaluation of a straight-line program, wire by
wire, with a computable recursion whose constants are rational numbers.

The bounds are stated in terms of positive real scale parameters `s`, such as the norms of the
inputs, each in a rational interval `[lo k, hi k]`, and of monomials `mono s d` in them. For each
wire with exact value `v` and computed value `x`, the recursion `Params.analyze` produces an
`Info` with exponent lists `vdeg` and `edeg` and nonnegative rationals `vb`, `rho`, and `kap` such
that

* `|v| ≤ vb * mono s vdeg`, and
* `|x - v| ≤ u * (rho * |v| + kap * mono s edeg)`, where `u` is the unit roundoff.

The relative part `rho * |v|` follows wires computed without cancellation, such as sums of squares
and quotients, and the absolute part `kap * mono s edeg` collects everything else, including every
underflow, which costs at most `η = u * 2 ^ emin` per rounding. The recursion also checks that no
rounding overflows, and that every divisor is bounded away from zero. The exponents of each wire
and any further facts about exact values, such as a lower bound on a divisor, come from an
annotation `Ann` of the instruction; the theorem `analyze_sound` assumes that the facts hold.

The theorem `Spec.sound` states the result for a whole program: when the recursion succeeds, which
`decide +kernel` checks, every wire satisfies its bounds, and the IEEE 754 evaluation raises no
exception, for fused and unfused multiply-adds alike.
-/

namespace OpenTanuki.FloatingPoint

/-- What is known about the sign of an exact value. -/
inductive Sign where
  | pos
  | neg
  | any
  deriving DecidableEq, Repr, Inhabited

namespace Sign

/-- The sign of the negation. -/
def flip : Sign → Sign
  | pos => neg
  | neg => pos
  | any => any

/-- The sign of a product or a quotient. -/
def mul : Sign → Sign → Sign
  | pos, pos => pos
  | neg, neg => pos
  | pos, neg => neg
  | neg, pos => neg
  | _, _ => any

/-- The sign of a rational constant. -/
def ofRat (c : ℚ) : Sign := if 0 ≤ c then pos else neg

/-- The sign information holds for the real number `v`. -/
def Holds : Sign → ℝ → Prop
  | pos, v => 0 ≤ v
  | neg, v => v ≤ 0
  | any, _ => True

theorem Holds.flip {s : Sign} {v : ℝ} (h : s.Holds v) : s.flip.Holds (-v) := by
  cases s <;> simp_all [Sign.flip, Holds]

theorem Holds.mul {s t : Sign} {v w : ℝ} (hs : s.Holds v) (ht : t.Holds w) :
    (s.mul t).Holds (v * w) := by
  cases s <;> cases t <;> simp_all [Sign.mul, Holds]
  · exact mul_nonneg hs ht
  · exact mul_nonpos_of_nonneg_of_nonpos hs ht
  · exact mul_nonpos_of_nonpos_of_nonneg hs ht
  · exact mul_nonneg_of_nonpos_of_nonpos hs ht

theorem Holds.div {s t : Sign} {v w : ℝ} (hs : s.Holds v) (ht : t.Holds w) :
    (s.mul t).Holds (v / w) := by
  rw [div_eq_mul_inv]
  apply hs.mul
  cases t <;> simp_all [Holds]

theorem holds_ofRat (c : ℚ) : (ofRat c).Holds (c : ℝ) := by
  unfold ofRat
  split_ifs with h
  · exact (show (0 : ℝ) ≤ c by exact_mod_cast h)
  · exact (show (c : ℝ) ≤ 0 by exact_mod_cast (le_of_lt (not_le.1 h)))

theorem abs_add_of_holds {s : Sign} {v w : ℝ} (hs : s ≠ any) (hv : s.Holds v) (hw : s.Holds w) :
    |v + w| = |v| + |w| := by
  cases s with
  | pos => simp only [Holds] at hv hw; rw [abs_of_nonneg hv, abs_of_nonneg hw,
      abs_of_nonneg (by linarith)]
  | neg => simp only [Holds] at hv hw; rw [abs_of_nonpos hv, abs_of_nonpos hw,
      abs_of_nonpos (by linarith)]; ring
  | any => exact absurd rfl hs

end Sign

/-- The bounds of one wire: the exponents `vdeg` of the value bound `vb`, the exponents `edeg` of
the absolute error bound `kap`, the relative error bound `rho`, the sign, the value of a
representable constant, and a lower bound on the magnitude of the exact value. -/
structure Info where
  vdeg : List ℤ
  vb : ℚ
  edeg : List ℤ
  rho : ℚ
  kap : ℚ
  sign : Sign
  cst : Option ℚ
  lower : Option (List ℤ × ℚ)
  deriving DecidableEq, Repr, Inhabited

/-- The annotation of an instruction: the exponents of the value and of the error bound of its
wire, and optionally a bound `|v| ≤ value * mono s vdeg` and a lower bound
`lam * mono s L ≤ |v|` on its exact value `v`, which the caller proves. -/
structure Ann where
  vdeg : List ℤ
  edeg : List ℤ
  value : Option ℚ
  lower : Option (List ℤ × ℚ)
  deriving DecidableEq, Repr

/-- The parameters of an analysis: the format, and the intervals of the scales. -/
structure Params where
  fmt : Format
  lo : List ℚ
  hi : List ℚ

/-- How the result of an operation is rounded: not at all, as a sum of two representable numbers,
in general, or as a product by a power of two below one. -/
inductive Rounding where
  | exact
  | sum
  | general
  | scaleDown
  deriving DecidableEq, Repr

/-- The rounding error of each kind of operation. -/
def Rounding.Holds (f : Format) : Rounding → ℝ → ℝ → Prop
  | exact, t, x => x = t
  | sum, t, x => |x - t| ≤ f.unitRoundoff * |t|
  | general, t, x => |x - t| ≤ f.unitRoundoff * |t| + f.underflowUnit
  | scaleDown, t, x => |x - t| ≤ f.underflowUnit

namespace Params

variable (P : Params)

/-- The unit roundoff. -/
def u : ℚ := P.fmt.unitRoundoff

/-- The factor that turns a bound by the monomial `d` into a bound by the monomial `e`. -/
def T (d e : List ℤ) : ℚ := maxMono P.lo P.hi (dsub d e)

/-- The underflow unit `η` in units of `u * mono s E`. -/
def eta (E : List ℤ) : ℚ := P.fmt.minNormal * P.T [] E

/-- The absolute error bound of a wire in units of `u * mono s E`. -/
def box (A : Info) (E : List ℤ) : ℚ := A.rho * A.vb * P.T A.vdeg E + A.kap * P.T A.edeg E

/-- The bounds after rounding, from the bounds `R` and `K` before rounding. -/
def finish (E : List ℤ) : Rounding → ℚ → ℚ → ℚ × ℚ
  | .exact, R, K => (R, K)
  | .sum, R, K => (1 + (1 + P.u) * R, (1 + P.u) * K)
  | .general, R, K => (1 + (1 + P.u) * R, (1 + P.u) * K + P.eta E)
  | .scaleDown, R, K => (R, K + P.eta E)

/-- The check that a value bounded by `vb * mono s V` with error bounds `R` and `K` before
rounding stays at most the largest finite number in magnitude on the whole box. -/
def fits (V E : List ℤ) (vb R K : ℚ) : Bool :=
  decide (vb * maxMono P.lo P.hi V * (1 + P.u * R) + P.u * K * maxMono P.lo P.hi E ≤
    P.fmt.maxFinite)

/-- The bounds of a new wire, after the checks of nonnegativity and overflow. -/
def mkInfo (a : Ann) (vbc : ℚ) (sign : Sign) (cst : Option ℚ) (R K : ℚ) (r : Rounding) :
    Option Info :=
  let vb := a.value.getD vbc
  if decide (0 ≤ vb) && decide (0 ≤ R) && decide (0 ≤ K) &&
      a.lower.all (fun l => decide (0 < l.2)) && P.fits a.vdeg a.edeg vb R K then
    some ⟨a.vdeg, vb, a.edeg, (P.finish a.edeg r R K).1, (P.finish a.edeg r R K).2, sign, cst,
      a.lower⟩
  else none

/-- The bounds before rounding of a sum of two wires with bounds `A` and `B`, where the second
operand has sign `sB`: a relative bound when both operands have the same known sign, and an
absolute bound otherwise. -/
def sumPre (A B : Info) (sB : Sign) (E : List ℤ) : ℚ × ℚ × Sign :=
  if A.sign = sB ∧ A.sign ≠ .any then
    (max A.rho B.rho, A.kap * P.T A.edeg E + B.kap * P.T B.edeg E, A.sign)
  else (0, P.box A E + P.box B E, .any)

/-- A representable constant `±2 ^ j` among the bounds, with its value and exponent. -/
def twoPow (A : Info) : Option (ℚ × ℤ) :=
  A.cst.bind fun c => (Format.ratTwoPow? c).map fun j => (c, j)

/-- The bounds before rounding of the product of wires `x` and `y` with bounds `A` and `B`, and
how it rounds. A product by a constant `±2 ^ j` is exact for `j ≥ 0` and loses at most `η`
otherwise. -/
def prodPre (A B : Info) (E : List ℤ) : ℚ × ℚ × Rounding :=
  match twoPow A with
  | some (c, j) => (B.rho, |c| * B.kap * P.T B.edeg E, if 0 ≤ j then .exact else .scaleDown)
  | none =>
    match twoPow B with
    | some (c, j) => (A.rho, |c| * A.kap * P.T A.edeg E, if 0 ≤ j then .exact else .scaleDown)
    | none =>
      (A.rho + B.rho + P.u * A.rho * B.rho,
        A.kap * B.vb * P.T (dadd A.edeg B.vdeg) E + B.kap * A.vb * P.T (dadd A.vdeg B.edeg) E +
          P.u * (A.rho * B.kap * A.vb * P.T (dadd A.vdeg B.edeg) E +
            A.kap * B.rho * B.vb * P.T (dadd A.edeg B.vdeg) E +
            A.kap * B.kap * P.T (dadd A.edeg B.edeg) E),
        .general)

/-- The sign of the product of wires `x` and `y`: a square is nonnegative. -/
def prodSign (x y : ℕ) (A B : Info) : Sign := if x = y then .pos else A.sign.mul B.sign

/-- One step of the recursion: the bounds of the wire defined by the instruction `i` with the
annotation `a`, from the bounds `I` of the earlier wires, or `none` when a check fails. -/
def step (I : List Info) (i : Instr) (a : Ann) : Option Info :=
  let V := a.vdeg
  let E := a.edeg
  match i with
  | .const c =>
    if P.fmt.ratIsFloat c then P.mkInfo a (|c| * P.T [] V) (Sign.ofRat c) (some c) 0 0 .exact
    else P.mkInfo a (|c| * P.T [] V) (Sign.ofRat c) none 0 0 .general
  | .neg x =>
    if x < I.length then
      let A := I.getD x default
      P.mkInfo a (A.vb * P.T A.vdeg V) A.sign.flip none A.rho (A.kap * P.T A.edeg E) .exact
    else none
  | .add x y =>
    if x < I.length ∧ y < I.length then
      let A := I.getD x default
      let B := I.getD y default
      let S := P.sumPre A B B.sign E
      P.mkInfo a (A.vb * P.T A.vdeg V + B.vb * P.T B.vdeg V) S.2.2 none S.1 S.2.1 .sum
    else none
  | .sub x y =>
    if x < I.length ∧ y < I.length then
      let A := I.getD x default
      let B := I.getD y default
      let S := P.sumPre A B B.sign.flip E
      P.mkInfo a (A.vb * P.T A.vdeg V + B.vb * P.T B.vdeg V) S.2.2 none S.1 S.2.1 .sum
    else none
  | .mul x y =>
    if x < I.length ∧ y < I.length then
      let A := I.getD x default
      let B := I.getD y default
      let Q := P.prodPre A B E
      P.mkInfo a (A.vb * B.vb * P.T (dadd A.vdeg B.vdeg) V) (prodSign x y A B) none Q.1 Q.2.1 Q.2.2
    else none
  | .div x y =>
    if x < I.length ∧ y < I.length then
      let A := I.getD x default
      let B := I.getD y default
      match B.lower with
      | some (L, lam) =>
        let eps := B.rho + B.kap * P.T B.edeg L / lam
        if 0 < lam ∧ P.u * eps < 1 then
          P.mkInfo a (A.vb * P.T (dsub A.vdeg L) V / lam) (A.sign.mul B.sign) none
            ((A.rho + B.rho) / (1 - P.u * eps))
            ((A.kap * P.T (dsub A.edeg L) E / lam +
              B.kap * A.vb * P.T (dsub (dsub (dadd A.vdeg B.edeg) L) L) E / (lam * lam)) /
              (1 - P.u * eps)) .general
        else none
      | none => none
    else none
  | .muladd x y z =>
    if x < I.length ∧ y < I.length ∧ z < I.length then
      let A := I.getD x default
      let B := I.getD y default
      let C := I.getD z default
      let Q := P.prodPre A B E
      let F := P.finish E Q.2.2 Q.1 Q.2.1
      let Vp := dadd A.vdeg B.vdeg
      let Pr : Info := ⟨Vp, A.vb * B.vb, E, F.1, F.2, prodSign x y A B, none, none⟩
      let S := P.sumPre Pr C C.sign E
      if decide (0 ≤ Q.1) && decide (0 ≤ Q.2.1) && P.fits Vp E (A.vb * B.vb) Q.1 Q.2.1 then
        P.mkInfo a (A.vb * B.vb * P.T Vp V + C.vb * P.T C.vdeg V) S.2.2 none S.1 S.2.1 .general
      else none
    else none

/-- The recursion over a program: the bounds of every wire, appended to the bounds `I` of the
earlier wires, or `none` when a check fails. -/
def analyze : List (Instr × Ann) → List Info → Option (List Info)
  | [], I => some I
  | (i, a) :: rest, I =>
    match P.step I i a with
    | some J => analyze rest (I ++ [J])
    | none => none

end Params

/-! ### Soundness -/

/-- The value and error bounds of `Info` hold for a wire with exact value `v` and computed value
`x`. -/
structure Bd (P : Params) (s : List ℝ) (v x : ℝ) (A : Info) : Prop where
  value : |v| ≤ A.vb * mono s A.vdeg
  error : |x - v| ≤ P.u * (A.rho * |v| + A.kap * mono s A.edeg)
  vb_nonneg : 0 ≤ A.vb
  rho_nonneg : 0 ≤ A.rho
  kap_nonneg : 0 ≤ A.kap

/-- Every bound of `Info` holds for a wire with exact value `v` and computed value `x`, which is
representable and finite. -/
structure WireGood (P : Params) (s : List ℝ) (v x : ℝ) (A : Info) : Prop where
  bd : Bd P s v x A
  isFloat : P.fmt.IsFloat x
  finite : |x| ≤ P.fmt.maxFinite
  sign : A.sign.Holds v
  cst : ∀ c, A.cst = some c → v = c ∧ x = c
  lower : ∀ L lam, A.lower = some (L, lam) → lam * mono s L ≤ |v|

/-- The facts that the annotation `a` states about the exact value `v` of its wire. -/
def AnnHolds (s : List ℝ) (a : Ann) (v : ℝ) : Prop :=
  (∀ ν, a.value = some ν → |v| ≤ ν * mono s a.vdeg) ∧
    (∀ L lam, a.lower = some (L, lam) → lam * mono s L ≤ |v|)

namespace Params

variable {P : Params}

theorem u_pos : (0 : ℝ) < P.u := P.fmt.unitRoundoff_pos

theorem T_nonneg {s : List ℝ} (hbox : InBox P.lo P.hi s) (d e : List ℤ) : (0 : ℝ) ≤ P.T d e := by
  unfold T; exact_mod_cast (maxMono_pos hbox _).le

theorem le_T {s : List ℝ} (hbox : InBox P.lo P.hi s) (d e : List ℤ) :
    mono s d ≤ P.T d e * mono s e :=
  mono_le_conv hbox d e

theorem eta_nonneg {s : List ℝ} (hbox : InBox P.lo P.hi s) (E : List ℤ) : (0 : ℝ) ≤ P.eta E := by
  unfold eta; push_cast
  exact mul_nonneg (by rw [Format.minNormal_cast]; positivity) (T_nonneg hbox _ _)

/-- The underflow unit is at most `u * eta E * mono s E`. -/
theorem underflow_le {s : List ℝ} (hbox : InBox P.lo P.hi s) (E : List ℤ) :
    (P.fmt.underflowUnit : ℝ) ≤ P.u * (P.eta E * mono s E) := by
  have h := le_T (P := P) hbox [] E
  rw [mono_nil_right] at h
  rw [Format.underflowUnit_eq, eta, u]
  push_cast
  have hm : (0 : ℝ) < P.fmt.minNormal := by rw [Format.minNormal_cast]; positivity
  have hu := P.fmt.unitRoundoff_pos
  calc (P.fmt.unitRoundoff : ℝ) * P.fmt.minNormal = P.fmt.unitRoundoff * (P.fmt.minNormal * 1) := by
        ring
    _ ≤ P.fmt.unitRoundoff * (P.fmt.minNormal * (P.T [] E * mono s E)) := by gcongr
    _ = _ := by ring

theorem finish_nonneg {s : List ℝ} (hbox : InBox P.lo P.hi s) {E : List ℤ} {r : Rounding}
    {R K : ℚ} (hR : 0 ≤ R) (hK : 0 ≤ K) :
    0 ≤ (P.finish E r R K).1 ∧ 0 ≤ (P.finish E r R K).2 := by
  have hu : (0 : ℚ) ≤ P.u := by exact_mod_cast u_pos.le
  have he : (0 : ℚ) ≤ P.eta E := by exact_mod_cast eta_nonneg hbox E
  cases r <;> simp only [finish] <;> constructor <;> positivity

theorem le_finish {E : List ℤ} {r : Rounding} {R K : ℚ} (hR : 0 ≤ R) (hK : 0 ≤ K)
    (he : 0 ≤ P.eta E) : R ≤ (P.finish E r R K).1 ∧ K ≤ (P.finish E r R K).2 := by
  have hu : (0 : ℚ) ≤ P.u := by exact_mod_cast u_pos.le
  cases r <;> simp only [finish] <;> constructor <;> nlinarith

/-- The error after rounding, from the error before rounding. -/
theorem finish_sound {s : List ℝ} (hbox : InBox P.lo P.hi s) {E : List ℤ} {r : Rounding}
    {R K : ℚ} {t v x : ℝ} (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hpre : |t - v| ≤ P.u * (R * |v| + K * mono s E)) (hr : r.Holds P.fmt t x) :
    |x - v| ≤ P.u * ((P.finish E r R K).1 * |v| + (P.finish E r R K).2 * mono s E) := by
  have hu := u_pos (P := P)
  have hη := underflow_le (P := P) hbox E
  have hσ := mono_pos hbox.pos E
  have htri : |x - v| ≤ |x - t| + |t - v| := by
    calc |x - v| = |(x - t) + (t - v)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have htv : |t| ≤ |v| + |t - v| := by
    calc |t| = |v + (t - v)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have hR' : (0 : ℝ) ≤ R := by exact_mod_cast hR
  have hK' : (0 : ℝ) ≤ K := by exact_mod_cast hK
  cases r with
  | exact =>
    simp only [Rounding.Holds] at hr
    simp only [finish, hr]; exact hpre
  | sum =>
    simp only [Rounding.Holds] at hr
    simp only [finish]; push_cast
    rw [← u] at hr
    have h1 : P.u * |t| ≤ P.u * (|v| + |t - v|) := by gcongr
    nlinarith [abs_nonneg v, abs_nonneg (t - v)]
  | general =>
    simp only [Rounding.Holds] at hr
    simp only [finish]; push_cast
    rw [← u] at hr
    have h1 : P.u * |t| ≤ P.u * (|v| + |t - v|) := by gcongr
    nlinarith [abs_nonneg v, abs_nonneg (t - v)]
  | scaleDown =>
    simp only [Rounding.Holds] at hr
    simp only [finish]; push_cast
    nlinarith

/-- A value whose error before rounding is bounded fits below the largest finite number. -/
theorem abs_le_of_fits {s : List ℝ} (hbox : InBox P.lo P.hi s) {V E : List ℤ} {vb R K : ℚ}
    {t v : ℝ} (hvb : 0 ≤ vb) (hR : 0 ≤ R) (hK : 0 ≤ K) (hv : |v| ≤ vb * mono s V)
    (hpre : |t - v| ≤ P.u * (R * |v| + K * mono s E)) (hfit : P.fits V E vb R K = true) :
    |t| ≤ P.fmt.maxFinite := by
  unfold fits at hfit
  have hfit' := of_decide_eq_true hfit
  have hfit'' : ((vb * maxMono P.lo P.hi V * (1 + P.u * R) + P.u * K * maxMono P.lo P.hi E : ℚ) :
      ℝ) ≤ P.fmt.maxFinite := by exact_mod_cast hfit'
  push_cast at hfit''
  have hu := u_pos (P := P)
  have hV := mono_le_maxMono hbox V
  have hE := mono_le_maxMono hbox E
  have hσV := mono_pos hbox.pos V
  have hσE := mono_pos hbox.pos E
  have hR' : (0 : ℝ) ≤ R := by exact_mod_cast hR
  have hK' : (0 : ℝ) ≤ K := by exact_mod_cast hK
  have hvb' : (0 : ℝ) ≤ vb := by exact_mod_cast hvb
  have htv : |t| ≤ |v| + |t - v| := by
    calc |t| = |v + (t - v)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have h1 : |v| ≤ vb * maxMono P.lo P.hi V := le_trans hv (by gcongr)
  have h2 : |t| ≤ |v| * (1 + P.u * R) + P.u * K * mono s E := by nlinarith [abs_nonneg v]
  have h3 : |v| * (1 + P.u * R) ≤ vb * maxMono P.lo P.hi V * (1 + P.u * R) := by
    apply mul_le_mul_of_nonneg_right h1; positivity
  have h4 : P.u * K * mono s E ≤ P.u * K * maxMono P.lo P.hi E := by gcongr
  linarith

/-- The checks of `mk`, and the bounds of the wire it returns. -/
theorem mk_sound {s : List ℝ} (hbox : InBox P.lo P.hi s) {a : Ann} {vbc : ℚ} {sign : Sign}
    {cst : Option ℚ} {R K : ℚ} {r : Rounding} {J : Info}
    (h : P.mkInfo a vbc sign cst R K r = some J) {v t x : ℝ} (hann : AnnHolds s a v)
    (hv : |v| ≤ vbc * mono s a.vdeg) (hpre : |t - v| ≤ P.u * (R * |v| + K * mono s a.edeg))
    (hr : r.Holds P.fmt t x) (hxt : x = t ∨ x = P.fmt.round t) (hx : P.fmt.IsFloat x)
    (hsign : sign.Holds v) (hcst : ∀ c, cst = some c → v = c ∧ x = c) :
    WireGood P s v x J ∧ |t| ≤ P.fmt.maxFinite := by
  unfold mkInfo at h
  dsimp only at h
  split_ifs at h with hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hvb, hR⟩, hK⟩, hlow⟩, hfit⟩ := hc
  cases h
  have hvb' : |v| ≤ (a.value.getD vbc : ℚ) * mono s a.vdeg := by
    cases hval : a.value with
    | none => simpa [hval] using hv
    | some ν => simpa [hval] using hann.1 ν hval
  have ht := abs_le_of_fits hbox hvb hR hK hvb' hpre hfit
  have hfin := finish_nonneg (P := P) hbox (E := a.edeg) (r := r) hR hK
  refine ⟨⟨⟨hvb', finish_sound hbox hR hK hpre hr, hvb, hfin.1, hfin.2⟩, hx, ?_, hsign, hcst,
    hann.2⟩, ht⟩
  rcases hxt with rfl | rfl
  · exact ht
  · exact P.fmt.abs_round_le_maxFinite ht

end Params

/-- The bounds of a wire hold for its negation, with the same coefficients. -/
theorem Bd.neg {P : Params} {s : List ℝ} {v x : ℝ} {A : Info} (h : Bd P s v x A) :
    Bd P s (-v) (-x) A where
  value := by rw [abs_neg]; exact h.value
  error := by
    rw [show -x - -v = -(x - v) by ring, abs_neg, abs_neg]
    exact h.error
  vb_nonneg := h.vb_nonneg
  rho_nonneg := h.rho_nonneg
  kap_nonneg := h.kap_nonneg

namespace Params

variable {P : Params}

theorem T_nonneg' {s : List ℝ} (hbox : InBox P.lo P.hi s) (d e : List ℤ) : (0 : ℚ) ≤ P.T d e :=
  (maxMono_pos hbox _).le

theorem _root_.OpenTanuki.FloatingPoint.Bd.err_le_box {P : Params} {s : List ℝ} (hbox : InBox P.lo P.hi s) {v x : ℝ} {A : Info}
    (h : Bd P s v x A) (E : List ℤ) : |x - v| ≤ P.u * (P.box A E * mono s E) := by
  have hu := u_pos (P := P)
  have h1 := le_T (P := P) hbox A.vdeg E
  have h2 := le_T (P := P) hbox A.edeg E
  have hr : (0 : ℝ) ≤ A.rho := by exact_mod_cast h.rho_nonneg
  have hk : (0 : ℝ) ≤ A.kap := by exact_mod_cast h.kap_nonneg
  have hvb : (0 : ℝ) ≤ A.vb := by exact_mod_cast h.vb_nonneg
  have hv : |v| ≤ A.vb * (P.T A.vdeg E * mono s E) :=
    le_trans h.value (mul_le_mul_of_nonneg_left h1 hvb)
  refine le_trans h.error ?_
  unfold box; push_cast
  apply mul_le_mul_of_nonneg_left _ hu.le
  have := mul_le_mul_of_nonneg_left hv hr
  have := mul_le_mul_of_nonneg_left h2 hk
  nlinarith

theorem box_nonneg {s : List ℝ} (hbox : InBox P.lo P.hi s) {v x : ℝ} {A : Info}
    (h : Bd P s v x A) (E : List ℤ) : 0 ≤ P.box A E := by
  unfold box
  have := T_nonneg' (P := P) hbox A.vdeg E
  have := T_nonneg' (P := P) hbox A.edeg E
  have := h.rho_nonneg
  have := h.vb_nonneg
  have := h.kap_nonneg
  positivity

theorem value_le_T {s : List ℝ} (hbox : InBox P.lo P.hi s) {v : ℝ} {vb : ℚ} {d : List ℤ}
    (hvb : (0 : ℚ) ≤ vb) (hv : |v| ≤ vb * mono s d) (V : List ℤ) :
    |v| ≤ (vb * P.T d V : ℚ) * mono s V := by
  have h1 := le_T (P := P) hbox d V
  have hvb' : (0 : ℝ) ≤ vb := by exact_mod_cast hvb
  push_cast
  calc |v| ≤ vb * mono s d := hv
    _ ≤ vb * (P.T d V * mono s V) := mul_le_mul_of_nonneg_left h1 hvb'
    _ = _ := by ring

/-- The bounds of a sum of two wires before rounding. -/
theorem sumPre_sound {s : List ℝ} (hbox : InBox P.lo P.hi s) {A B : Info} {sB : Sign}
    {E : List ℤ} {va xa vb xb : ℝ} (hA : Bd P s va xa A) (hB : Bd P s vb xb B)
    (hsA : A.sign.Holds va) (hsB : sB.Holds vb) :
    |(xa + xb) - (va + vb)| ≤ P.u * ((P.sumPre A B sB E).1 * |va + vb| +
        (P.sumPre A B sB E).2.1 * mono s E) ∧
      (P.sumPre A B sB E).2.2.Holds (va + vb) ∧ 0 ≤ (P.sumPre A B sB E).1 ∧
      0 ≤ (P.sumPre A B sB E).2.1 := by
  have hu := u_pos (P := P)
  have htri : |(xa + xb) - (va + vb)| ≤ |xa - va| + |xb - vb| := by
    calc |(xa + xb) - (va + vb)| = |(xa - va) + (xb - vb)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  unfold sumPre
  split_ifs with hs
  · obtain ⟨heq, hany⟩ := hs
    subst heq
    have habs := Sign.abs_add_of_holds hany hsA hsB
    have hra : (0 : ℝ) ≤ A.rho := by exact_mod_cast hA.rho_nonneg
    have hrb : (0 : ℝ) ≤ B.rho := by exact_mod_cast hB.rho_nonneg
    have hka : (0 : ℝ) ≤ A.kap := by exact_mod_cast hA.kap_nonneg
    have hkb : (0 : ℝ) ≤ B.kap := by exact_mod_cast hB.kap_nonneg
    have h1 := le_T (P := P) hbox A.edeg E
    have h2 := le_T (P := P) hbox B.edeg E
    have hma : (A.rho : ℝ) ≤ max (A.rho : ℝ) (B.rho : ℝ) := le_max_left _ _
    have hmb : (B.rho : ℝ) ≤ max (A.rho : ℝ) (B.rho : ℝ) := le_max_right _ _
    have hsum : A.sign.Holds (va + vb) := by
      cases hA' : A.sign <;> simp_all [Sign.Holds] <;> linarith
    have hT1 := T_nonneg' (P := P) hbox A.edeg E
    have hT2 := T_nonneg' (P := P) hbox B.edeg E
    refine ⟨?_, hsum, le_trans hA.rho_nonneg (le_max_left _ _),
      add_nonneg (mul_nonneg hA.kap_nonneg hT1) (mul_nonneg hB.kap_nonneg hT2)⟩
    refine le_trans htri ?_
    have ea := hA.error
    have eb := hB.error
    push_cast
    rw [habs]
    have k1 := mul_le_mul_of_nonneg_left h1 hka
    have k2 := mul_le_mul_of_nonneg_left h2 hkb
    have r1 := mul_le_mul_of_nonneg_right hma (abs_nonneg va)
    have r2 := mul_le_mul_of_nonneg_right hmb (abs_nonneg vb)
    have hsum' : (A.rho : ℝ) * |va| + A.kap * mono s A.edeg + (B.rho * |vb| + B.kap * mono s B.edeg) ≤
        max (A.rho : ℝ) (B.rho : ℝ) * (|va| + |vb|) +
          (A.kap * (P.T A.edeg E : ℝ) + B.kap * (P.T B.edeg E : ℝ)) * mono s E := by
      nlinarith
    have := mul_le_mul_of_nonneg_left hsum' hu.le
    nlinarith
  · refine ⟨?_, trivial, le_rfl, ?_⟩
    · refine le_trans htri ?_
      have ea := hA.err_le_box hbox E
      have eb := hB.err_le_box hbox E
      push_cast
      nlinarith [abs_nonneg (va + vb)]
    · exact add_nonneg (box_nonneg hbox hA E) (box_nonneg hbox hB E)

theorem twoPow_spec {A : Info} {c : ℚ} {j : ℤ} (h : twoPow A = some (c, j)) :
    A.cst = some c ∧ |(c : ℝ)| = (2 : ℝ) ^ j := by
  unfold twoPow at h
  cases hc : A.cst with
  | none => simp [hc] at h
  | some c' =>
    rw [hc] at h
    simp only [Option.bind_some, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨j', hj', rfl, rfl⟩ := h
    exact ⟨rfl, Format.abs_eq_of_ratTwoPow? hj'⟩

/-- A product by `±2 ^ j` rounds exactly for `j ≥ 0` and with error at most `η` otherwise. -/
theorem rounding_twoPow {c : ℚ} {j : ℤ} (hc : |(c : ℝ)| = (2 : ℝ) ^ j) {y : ℝ}
    (hy : P.fmt.IsFloat y) :
    (if 0 ≤ j then Rounding.exact else Rounding.scaleDown).Holds P.fmt (c * y)
      (P.fmt.round (c * y)) := by
  have hcy : ∃ y', P.fmt.IsFloat y' ∧ (c : ℝ) * y = (2 : ℝ) ^ j * y' := by
    rcases abs_eq (by positivity : (0 : ℝ) ≤ 2 ^ j) |>.1 hc with h | h
    · exact ⟨y, hy, by rw [h]⟩
    · exact ⟨-y, hy.neg, by rw [h]; ring⟩
  obtain ⟨y', hy', he⟩ := hcy
  rw [he]
  split_ifs with hj
  · exact P.fmt.round_two_zpow_mul_of_nonneg hy' hj
  · exact P.fmt.abs_round_two_zpow_mul_sub_le hy' j

/-- The bounds of a product of two wires before rounding, and its rounding. -/
theorem prodPre_sound {s : List ℝ} (hbox : InBox P.lo P.hi s) {A B : Info} {E : List ℤ}
    {va xa vb xb : ℝ} (hA : Bd P s va xa A) (hB : Bd P s vb xb B)
    (hcA : ∀ c, A.cst = some c → va = c ∧ xa = c) (hcB : ∀ c, B.cst = some c → vb = c ∧ xb = c)
    (hfA : P.fmt.IsFloat xa) (hfB : P.fmt.IsFloat xb) :
    |xa * xb - va * vb| ≤ P.u * ((P.prodPre A B E).1 * |va * vb| +
        (P.prodPre A B E).2.1 * mono s E) ∧
      (P.prodPre A B E).2.2.Holds P.fmt (xa * xb) (P.fmt.round (xa * xb)) ∧
      0 ≤ (P.prodPre A B E).1 ∧ 0 ≤ (P.prodPre A B E).2.1 := by
  have hu := u_pos (P := P)
  have hra : (0 : ℝ) ≤ A.rho := by exact_mod_cast hA.rho_nonneg
  have hrb : (0 : ℝ) ≤ B.rho := by exact_mod_cast hB.rho_nonneg
  have hka : (0 : ℝ) ≤ A.kap := by exact_mod_cast hA.kap_nonneg
  have hkb : (0 : ℝ) ≤ B.kap := by exact_mod_cast hB.kap_nonneg
  have hva : (0 : ℝ) ≤ A.vb := by exact_mod_cast hA.vb_nonneg
  have hvb : (0 : ℝ) ≤ B.vb := by exact_mod_cast hB.vb_nonneg
  have hσE := mono_pos hbox.pos E
  unfold prodPre
  cases htA : twoPow A with
  | some p =>
    obtain ⟨c, j⟩ := p
    obtain ⟨hcst, hc⟩ := twoPow_spec htA
    obtain ⟨rfl, rfl⟩ := hcA c hcst
    simp only
    refine ⟨?_, rounding_twoPow hc hfB, hB.rho_nonneg,
      mul_nonneg (mul_nonneg (abs_nonneg _) hB.kap_nonneg) (T_nonneg' hbox _ _)⟩
    have h1 := le_T (P := P) hbox B.edeg E
    have e := hB.error
    push_cast
    rw [← mul_sub, abs_mul, abs_mul, hc]
    have hk := mul_le_mul_of_nonneg_left h1 hkb
    have h2 : (2 : ℝ) ^ j * |xb - vb| ≤ (2 : ℝ) ^ j * (P.u * (B.rho * |vb| + B.kap * mono s B.edeg)) :=
      mul_le_mul_of_nonneg_left e (by positivity)
    have h3 : (2 : ℝ) ^ j * (B.kap * mono s B.edeg) ≤
        (2 : ℝ) ^ j * (B.kap * (P.T B.edeg E * mono s E)) := mul_le_mul_of_nonneg_left hk (by positivity)
    nlinarith [abs_nonneg vb]
  | none =>
    cases htB : twoPow B with
    | some p =>
      obtain ⟨c, j⟩ := p
      obtain ⟨hcst, hc⟩ := twoPow_spec htB
      obtain ⟨rfl, rfl⟩ := hcB c hcst
      simp only
      refine ⟨?_, by rw [mul_comm]; exact rounding_twoPow hc hfA, hA.rho_nonneg,
        mul_nonneg (mul_nonneg (abs_nonneg _) hA.kap_nonneg) (T_nonneg' hbox _ _)⟩
      have h1 := le_T (P := P) hbox A.edeg E
      have e := hA.error
      push_cast
      rw [← sub_mul, abs_mul, abs_mul, hc]
      have hk := mul_le_mul_of_nonneg_left h1 hka
      have h2 : |xa - va| * (2 : ℝ) ^ j ≤ (P.u * (A.rho * |va| + A.kap * mono s A.edeg)) * 2 ^ j :=
        mul_le_mul_of_nonneg_right e (by positivity)
      have h3 : (A.kap * mono s A.edeg) * (2 : ℝ) ^ j ≤
          (A.kap * (P.T A.edeg E * mono s E)) * 2 ^ j := mul_le_mul_of_nonneg_right hk (by positivity)
      nlinarith [abs_nonneg va]
    | none =>
      simp only
      have hT1 := T_nonneg' (P := P) hbox (dadd A.edeg B.vdeg) E
      have hT2 := T_nonneg' (P := P) hbox (dadd A.vdeg B.edeg) E
      have hT3 := T_nonneg' (P := P) hbox (dadd A.edeg B.edeg) E
      have hu' : (0 : ℚ) ≤ P.u := by exact_mod_cast hu.le
      refine ⟨?_, P.fmt.abs_round_sub_le _, by
        have := hA.rho_nonneg; have := hB.rho_nonneg; positivity, by
        have := hA.rho_nonneg; have := hB.rho_nonneg; have := hA.kap_nonneg
        have := hB.kap_nonneg; have := hA.vb_nonneg; have := hB.vb_nonneg; positivity⟩
      -- the three monomial conversions
      have hs := hbox.pos
      have c1 : mono s A.edeg * mono s B.vdeg ≤ P.T (dadd A.edeg B.vdeg) E * mono s E := by
        rw [← mono_dadd hs]; exact le_T hbox _ _
      have c2 : mono s A.vdeg * mono s B.edeg ≤ P.T (dadd A.vdeg B.edeg) E * mono s E := by
        rw [← mono_dadd hs]; exact le_T hbox _ _
      have c3 : mono s A.edeg * mono s B.edeg ≤ P.T (dadd A.edeg B.edeg) E * mono s E := by
        rw [← mono_dadd hs]; exact le_T hbox _ _
      have σa := mono_pos hs A.edeg
      have σb := mono_pos hs B.edeg
      set ea := |xa - va|
      set eb := |xb - vb|
      have hea : ea ≤ P.u * (A.rho * |va| + A.kap * mono s A.edeg) := hA.error
      have heb : eb ≤ P.u * (B.rho * |vb| + B.kap * mono s B.edeg) := hB.error
      have hva' : |va| ≤ A.vb * mono s A.vdeg := hA.value
      have hvb' : |vb| ≤ B.vb * mono s B.vdeg := hB.value
      have htri : |xa * xb - va * vb| ≤ ea * |vb| + |va| * eb + ea * eb := by
        have : xa * xb - va * vb = (xa - va) * vb + va * (xb - vb) + (xa - va) * (xb - vb) := by ring
        rw [this]
        calc _ ≤ |(xa - va) * vb + va * (xb - vb)| + |(xa - va) * (xb - vb)| := abs_add_le _ _
          _ ≤ |(xa - va) * vb| + |va * (xb - vb)| + |(xa - va) * (xb - vb)| := by
            gcongr; exact abs_add_le _ _
          _ = _ := by rw [abs_mul, abs_mul, abs_mul]
      -- products of the value bounds with the monomials
      have m1 : mono s A.edeg * |vb| ≤ B.vb * (P.T (dadd A.edeg B.vdeg) E * mono s E) := by
        calc mono s A.edeg * |vb| ≤ mono s A.edeg * (B.vb * mono s B.vdeg) :=
              mul_le_mul_of_nonneg_left hvb' σa.le
          _ = B.vb * (mono s A.edeg * mono s B.vdeg) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left c1 hvb
      have m2 : |va| * mono s B.edeg ≤ A.vb * (P.T (dadd A.vdeg B.edeg) E * mono s E) := by
        calc |va| * mono s B.edeg ≤ (A.vb * mono s A.vdeg) * mono s B.edeg :=
              mul_le_mul_of_nonneg_right hva' σb.le
          _ = A.vb * (mono s A.vdeg * mono s B.edeg) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left c2 hva
      have k1 : ea * |vb| ≤ P.u * (A.rho * (|va| * |vb|) +
          A.kap * (B.vb * (P.T (dadd A.edeg B.vdeg) E * mono s E))) := by
        calc ea * |vb| ≤ P.u * (A.rho * |va| + A.kap * mono s A.edeg) * |vb| :=
              mul_le_mul_of_nonneg_right hea (abs_nonneg _)
          _ = P.u * (A.rho * (|va| * |vb|) + A.kap * (mono s A.edeg * |vb|)) := by ring
          _ ≤ _ := by gcongr
      have k2 : |va| * eb ≤ P.u * (B.rho * (|va| * |vb|) +
          B.kap * (A.vb * (P.T (dadd A.vdeg B.edeg) E * mono s E))) := by
        calc |va| * eb ≤ |va| * (P.u * (B.rho * |vb| + B.kap * mono s B.edeg)) :=
              mul_le_mul_of_nonneg_left heb (abs_nonneg _)
          _ = P.u * (B.rho * (|va| * |vb|) + B.kap * (|va| * mono s B.edeg)) := by ring
          _ ≤ _ := by gcongr
      have k3 : ea * eb ≤ P.u * P.u * (A.rho * B.rho * (|va| * |vb|) +
          A.rho * B.kap * (A.vb * (P.T (dadd A.vdeg B.edeg) E * mono s E)) +
          A.kap * B.rho * (B.vb * (P.T (dadd A.edeg B.vdeg) E * mono s E)) +
          A.kap * B.kap * (P.T (dadd A.edeg B.edeg) E * mono s E)) := by
        have hea0 : 0 ≤ ea := abs_nonneg _
        calc ea * eb ≤ (P.u * (A.rho * |va| + A.kap * mono s A.edeg)) *
              (P.u * (B.rho * |vb| + B.kap * mono s B.edeg)) := mul_le_mul hea heb (abs_nonneg _)
                (by positivity)
          _ = P.u * P.u * (A.rho * B.rho * (|va| * |vb|) + A.rho * B.kap * (|va| * mono s B.edeg) +
              A.kap * B.rho * (mono s A.edeg * |vb|) +
              A.kap * B.kap * (mono s A.edeg * mono s B.edeg)) := by ring
          _ ≤ _ := by gcongr
      refine le_trans htri ?_
      rw [abs_mul]
      push_cast
      nlinarith [k1, k2, k3]

/-- The bounds of a quotient of two wires before rounding, when the divisor is bounded away from
zero by `lam * mono s L`. The relative error bounds of the dividend and the divisor add up, the
absolute error bounds are divided by the lower bound, and `eps`, the relative error bound of the
divisor on the whole box, enters only through the factor `1 / (1 - u * eps)`. -/
theorem div_pre {s : List ℝ} (hbox : InBox P.lo P.hi s) {A B : Info} {E L : List ℤ} {lam eps : ℚ}
    {va xa vb xb : ℝ} (hA : Bd P s va xa A) (hB : Bd P s vb xb B)
    (hlow : (lam : ℝ) * mono s L ≤ |vb|) (hlam : 0 < lam)
    (heps_def : eps = B.rho + B.kap * P.T B.edeg L / lam) (heps : P.u * eps < 1) :
    xb ≠ 0 ∧ |xa / xb - va / vb| ≤ P.u * (((A.rho + B.rho) / (1 - P.u * eps) : ℚ) * |va / vb| +
      ((A.kap * P.T (dsub A.edeg L) E / lam +
        B.kap * A.vb * P.T (dsub (dsub (dadd A.vdeg B.edeg) L) L) E / (lam * lam)) /
        (1 - P.u * eps) : ℚ) * mono s E) := by
  have hu := u_pos (P := P)
  have hs := hbox.pos
  have hlam' : (0 : ℝ) < lam := by exact_mod_cast hlam
  have hσL := mono_pos hs L
  have hσE := mono_pos hs E
  have hσb := mono_pos hs B.edeg
  have hvb0 : 0 < |vb| := lt_of_lt_of_le (by positivity) hlow
  have hra : (0 : ℝ) ≤ A.rho := by exact_mod_cast hA.rho_nonneg
  have hka : (0 : ℝ) ≤ A.kap := by exact_mod_cast hA.kap_nonneg
  have hva : (0 : ℝ) ≤ A.vb := by exact_mod_cast hA.vb_nonneg
  have hrb : (0 : ℝ) ≤ B.rho := by exact_mod_cast hB.rho_nonneg
  have hkb : (0 : ℝ) ≤ B.kap := by exact_mod_cast hB.kap_nonneg
  have hT := T_nonneg (P := P) hbox B.edeg L
  have hT1 := T_nonneg (P := P) hbox (dsub A.edeg L) E
  have hT2 := T_nonneg (P := P) hbox (dsub (dsub (dadd A.vdeg B.edeg) L) L) E
  have heps_def' : (eps : ℝ) = B.rho + B.kap * P.T B.edeg L / lam := by
    rw [heps_def]; push_cast; ring
  have heps0 : (0 : ℝ) ≤ eps := by rw [heps_def']; positivity
  have heps1 : (P.u : ℝ) * eps < 1 := by exact_mod_cast heps
  have hden : (0 : ℝ) < 1 - P.u * eps := by linarith
  have hσL' : mono s L ≤ |vb| / lam := by rw [le_div_iff₀ hlam']; linarith
  -- the relative error of the divisor on the box
  have hdb : |xb - vb| ≤ P.u * eps * |vb| := by
    have h1 := le_T (P := P) hbox B.edeg L
    have h2 : mono s B.edeg ≤ P.T B.edeg L * (|vb| / lam) :=
      le_trans h1 (mul_le_mul_of_nonneg_left hσL' hT)
    calc |xb - vb| ≤ P.u * (B.rho * |vb| + B.kap * mono s B.edeg) := hB.error
      _ ≤ P.u * (B.rho * |vb| + B.kap * (P.T B.edeg L * (|vb| / lam))) := by gcongr
      _ = P.u * eps * |vb| := by rw [heps_def']; field_simp
  have hxb : (1 - P.u * eps) * |vb| ≤ |xb| := by
    have : |vb| - |xb - vb| ≤ |xb| := by
      have := abs_sub_abs_le_abs_sub vb xb
      rw [abs_sub_comm] at this; linarith
    nlinarith
  have hxb0 : 0 < |xb| := lt_of_lt_of_le (by positivity) hxb
  refine ⟨abs_pos.1 hxb0, ?_⟩
  -- the monomials of the errors relative to the divisor
  have hσa : mono s A.edeg ≤ P.T (dsub A.edeg L) E * mono s E * (|vb| / lam) := by
    have h1 : mono s A.edeg = mono s (dsub A.edeg L) * mono s L := by
      rw [mono_dsub hs]; field_simp
    rw [h1]
    exact mul_le_mul (le_T hbox _ _) hσL' hσL.le (by positivity)
  have hσab : |va| * mono s B.edeg ≤ A.vb * (P.T (dsub (dsub (dadd A.vdeg B.edeg) L) L) E *
      mono s E * (|vb| / lam) * (|vb| / lam)) := by
    have h1 : mono s A.vdeg * mono s B.edeg =
        mono s (dsub (dsub (dadd A.vdeg B.edeg) L) L) * mono s L * mono s L := by
      rw [mono_dsub hs, mono_dsub hs, mono_dadd hs]; field_simp
    calc |va| * mono s B.edeg ≤ (A.vb * mono s A.vdeg) * mono s B.edeg :=
          mul_le_mul_of_nonneg_right hA.value hσb.le
      _ = A.vb * (mono s (dsub (dsub (dadd A.vdeg B.edeg) L) L) * mono s L * mono s L) := by
          rw [mul_assoc, h1]
      _ ≤ A.vb * (P.T (dsub (dsub (dadd A.vdeg B.edeg) L) L) E * mono s E * (|vb| / lam) *
          (|vb| / lam)) := by
          gcongr
          exact le_T hbox _ _
  have hnum : |(xa - va) * vb - va * (xb - vb)| ≤
      P.u * |vb| * ((A.rho + B.rho) * |va| + A.kap * P.T (dsub A.edeg L) E * mono s E * |vb| / lam +
        B.kap * A.vb * P.T (dsub (dsub (dadd A.vdeg B.edeg) L) L) E * mono s E * |vb| /
          (lam * lam)) := by
    calc |(xa - va) * vb - va * (xb - vb)| ≤ |(xa - va) * vb| + |va * (xb - vb)| := abs_sub _ _
      _ = |xa - va| * |vb| + |va| * |xb - vb| := by rw [abs_mul, abs_mul]
      _ ≤ (P.u * (A.rho * |va| + A.kap * mono s A.edeg)) * |vb| +
          |va| * (P.u * (B.rho * |vb| + B.kap * mono s B.edeg)) := by
        gcongr
        · exact hA.error
        · exact hB.error
      _ = P.u * |vb| * ((A.rho + B.rho) * |va| + A.kap * mono s A.edeg) +
          P.u * B.kap * (|va| * mono s B.edeg) := by ring
      _ ≤ P.u * |vb| * ((A.rho + B.rho) * |va| +
            A.kap * (P.T (dsub A.edeg L) E * mono s E * (|vb| / lam))) +
          P.u * B.kap * (A.vb * (P.T (dsub (dsub (dadd A.vdeg B.edeg) L) L) E *
            mono s E * (|vb| / lam) * (|vb| / lam))) := by gcongr
      _ = _ := by field_simp
  have hdenom : (1 - P.u * eps) * |vb| * |vb| ≤ |xb * vb| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hxb (abs_nonneg _)
  have heq : xa / xb - va / vb = ((xa - va) * vb - va * (xb - vb)) / (xb * vb) := by
    field_simp [abs_pos.1 hxb0, abs_pos.1 hvb0]; ring
  rw [heq, abs_div, div_le_iff₀ (lt_of_lt_of_le (by positivity) hdenom), abs_div]
  push_cast
  have hR : (0 : ℝ) ≤ P.u * ((A.rho + B.rho) / (1 - P.u * eps) * (|va| / |vb|) +
      (A.kap * P.T (dsub A.edeg L) E / lam +
        B.kap * A.vb * P.T (dsub (dsub (dadd A.vdeg B.edeg) L) L) E / (lam * lam)) /
        (1 - P.u * eps) * mono s E) := by positivity
  calc |(xa - va) * vb - va * (xb - vb)|
      ≤ P.u * |vb| * ((A.rho + B.rho) * |va| + A.kap * P.T (dsub A.edeg L) E * mono s E * |vb| / lam +
        B.kap * A.vb * P.T (dsub (dsub (dadd A.vdeg B.edeg) L) L) E * mono s E * |vb| /
          (lam * lam)) := hnum
    _ = P.u * ((A.rho + B.rho) / (1 - P.u * eps) * (|va| / |vb|) +
          (A.kap * P.T (dsub A.edeg L) E / lam +
            B.kap * A.vb * P.T (dsub (dsub (dadd A.vdeg B.edeg) L) L) E / (lam * lam)) /
            (1 - P.u * eps) * mono s E) * ((1 - P.u * eps) * |vb| * |vb|) := by
        field_simp
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hdenom hR

/-- The invariant of the recursion: the lists of exact values, computed values, and bounds have
the same length, and every wire satisfies its bounds. -/
def Good (P : Params) (s : List ℝ) (ex fl : List ℝ) (I : List Info) : Prop :=
  ex.length = I.length ∧ fl.length = I.length ∧
    ∀ k < I.length, WireGood P s (ex.getD k 0) (fl.getD k 0) (I.getD k default)

theorem abs_add_le_vb {s : List ℝ} (hbox : InBox P.lo P.hi s) {va vb : ℝ} {A B : Info}
    (hA : |va| ≤ A.vb * mono s A.vdeg) (hB : |vb| ≤ B.vb * mono s B.vdeg) (hAn : 0 ≤ A.vb)
    (hBn : 0 ≤ B.vb) (V : List ℤ) :
    |va + vb| ≤ (A.vb * P.T A.vdeg V + B.vb * P.T B.vdeg V : ℚ) * mono s V := by
  have h1 := value_le_T hbox hAn hA V
  have h2 := value_le_T hbox hBn hB V
  push_cast at h1 h2 ⊢
  calc |va + vb| ≤ |va| + |vb| := abs_add_le _ _
    _ ≤ _ := by linarith

theorem abs_mul_le_vb {s : List ℝ} (hbox : InBox P.lo P.hi s) {va vb : ℝ} {A B : Info}
    (hA : |va| ≤ A.vb * mono s A.vdeg) (hB : |vb| ≤ B.vb * mono s B.vdeg) (hAn : 0 ≤ A.vb)
    (_hBn : 0 ≤ B.vb) : |va * vb| ≤ (A.vb * B.vb : ℚ) * mono s (dadd A.vdeg B.vdeg) := by
  rw [abs_mul, mono_dadd hbox.pos]
  push_cast
  have hAn' : (0 : ℝ) ≤ A.vb := by exact_mod_cast hAn
  calc |va| * |vb| ≤ (A.vb * mono s A.vdeg) * (B.vb * mono s B.vdeg) :=
        mul_le_mul hA hB (abs_nonneg _) (le_trans (abs_nonneg _) hA)
    _ = _ := by ring

theorem prodSign_holds {x y : ℕ} {A B : Info} {ex : List ℝ} (hA : A.sign.Holds (ex.getD x 0))
    (hB : B.sign.Holds (ex.getD y 0)) :
    (prodSign x y A B).Holds (ex.getD x 0 * ex.getD y 0) := by
  unfold prodSign
  split_ifs with h
  · subst h; exact mul_self_nonneg _
  · exact hA.mul hB

/-- One step of the recursion is sound: the new wire satisfies its bounds, and its instruction
raises no exception. -/
theorem step_sound {s : List ℝ} (hbox : InBox P.lo P.hi s) {ex fl : List ℝ} {I : List Info}
    (hG : Good P s ex fl I) {i : Instr} {a : Ann} {J : Info} (h : P.step I i a = some J)
    (hann : AnnHolds s a (i.exact ex)) (fused : Bool) :
    WireGood P s (i.exact ex) (i.float P.fmt fused fl) J ∧ i.Safe P.fmt fused fl := by
  obtain ⟨hlex, hlfl, hgood⟩ := hG
  have hu := u_pos (P := P)
  cases i with
  | const c =>
    simp only [step] at h
    have hv : |(c : ℝ)| ≤ (|c| * P.T [] a.vdeg : ℚ) * mono s a.vdeg := by
      have := value_le_T (P := P) hbox (abs_nonneg c) (v := (c : ℝ)) (d := [])
        (by rw [mono_nil_right]; push_cast; simp) a.vdeg
      exact this
    have hpre : |(c : ℝ) - c| ≤ P.u * ((0 : ℚ) * |(c : ℝ)| + (0 : ℚ) * mono s a.edeg) := by simp
    split_ifs at h with hc
    · have hfl := P.fmt.isFloat_of_ratIsFloat hc
      have hr := P.fmt.round_of_isFloat hfl
      have := mk_sound hbox h hann hv hpre (r := .exact) (x := P.fmt.round c)
        (by simp only [Rounding.Holds]; exact hr) (Or.inr rfl) (P.fmt.isFloat_round _)
        (Sign.holds_ofRat c) (by intro c' hc'; cases hc'; exact ⟨rfl, hr⟩)
      exact ⟨this.1, this.2⟩
    · have := mk_sound hbox h hann hv hpre (r := .general) (x := P.fmt.round c)
        (P.fmt.abs_round_sub_le _) (Or.inr rfl) (P.fmt.isFloat_round _)
        (Sign.holds_ofRat c) (by intro c' hc'; cases hc')
      exact ⟨this.1, this.2⟩
  | neg x =>
    simp only [step] at h
    split_ifs at h with hx
    have gA := hgood x hx
    have hv := value_le_T (P := P) hbox gA.bd.vb_nonneg gA.bd.value a.vdeg
    rw [← abs_neg] at hv
    have hpre : |-(fl.getD x 0) - -(ex.getD x 0)| ≤ P.u * ((I.getD x default).rho *
        |-(ex.getD x 0)| + ((I.getD x default).kap * P.T (I.getD x default).edeg a.edeg : ℚ) *
        mono s a.edeg) := by
      rw [show -(fl.getD x 0) - -(ex.getD x 0) = -(fl.getD x 0 - ex.getD x 0) by ring, abs_neg,
        abs_neg]
      refine le_trans gA.bd.error ?_
      have h1 := le_T (P := P) hbox (I.getD x default).edeg a.edeg
      have hk : (0 : ℝ) ≤ (I.getD x default).kap := by exact_mod_cast gA.bd.kap_nonneg
      have h2 : ((I.getD x default).kap : ℝ) * mono s (I.getD x default).edeg ≤
          (I.getD x default).kap * (P.T (I.getD x default).edeg a.edeg * mono s a.edeg) :=
        mul_le_mul_of_nonneg_left h1 hk
      push_cast
      apply mul_le_mul_of_nonneg_left _ hu.le
      linarith
    have := mk_sound hbox h hann hv hpre (r := .exact) (x := -(fl.getD x 0)) rfl (Or.inl rfl)
      gA.isFloat.neg gA.sign.flip (by intro c hc; cases hc)
    exact ⟨this.1, trivial⟩
  | add x y =>
    simp only [step] at h
    split_ifs at h with hxy
    obtain ⟨hx, hy⟩ := hxy
    have gA := hgood x hx
    have gB := hgood y hy
    have hS := sumPre_sound (P := P) (E := a.edeg) hbox gA.bd gB.bd gA.sign gB.sign
    have hv := abs_add_le_vb hbox gA.bd.value gB.bd.value gA.bd.vb_nonneg gB.bd.vb_nonneg a.vdeg
    have := mk_sound hbox h hann hv hS.1 (r := .sum)
      (x := P.fmt.round (fl.getD x 0 + fl.getD y 0))
      (P.fmt.abs_round_add_sub_le gA.isFloat gB.isFloat) (Or.inr rfl) (P.fmt.isFloat_round _)
      hS.2.1 (by intro c hc; cases hc)
    exact ⟨this.1, this.2⟩
  | sub x y =>
    simp only [step] at h
    split_ifs at h with hxy
    obtain ⟨hx, hy⟩ := hxy
    have gA := hgood x hx
    have gB := hgood y hy
    have hS := sumPre_sound (P := P) (E := a.edeg) hbox gA.bd gB.bd.neg gA.sign gB.sign.flip
    have hv := abs_add_le_vb hbox gA.bd.value gB.bd.neg.value gA.bd.vb_nonneg gB.bd.vb_nonneg
      a.vdeg
    simp only [← sub_eq_add_neg] at hS hv
    have := mk_sound hbox h hann hv hS.1 (r := .sum)
      (x := P.fmt.round (fl.getD x 0 - fl.getD y 0))
      (P.fmt.abs_round_sub_sub_le gA.isFloat gB.isFloat) (Or.inr rfl) (P.fmt.isFloat_round _)
      hS.2.1 (by intro c hc; cases hc)
    exact ⟨this.1, this.2⟩
  | mul x y =>
    simp only [step] at h
    split_ifs at h with hxy
    obtain ⟨hx, hy⟩ := hxy
    have gA := hgood x hx
    have gB := hgood y hy
    have hQ := prodPre_sound (P := P) (E := a.edeg) hbox gA.bd gB.bd gA.cst gB.cst gA.isFloat
      gB.isFloat
    have hv := value_le_T (P := P) hbox (mul_nonneg gA.bd.vb_nonneg gB.bd.vb_nonneg)
      (abs_mul_le_vb hbox gA.bd.value gB.bd.value gA.bd.vb_nonneg gB.bd.vb_nonneg) a.vdeg
    have := mk_sound hbox h hann hv hQ.1 hQ.2.1 (Or.inr rfl) (P.fmt.isFloat_round _)
      (prodSign_holds gA.sign gB.sign) (by intro c hc; cases hc)
    exact ⟨this.1, this.2⟩
  | div x y =>
    simp only [step] at h
    split_ifs at h with hxy
    obtain ⟨hx, hy⟩ := hxy
    have gA := hgood x hx
    have gB := hgood y hy
    split at h
    · rename_i L lam hL
      split_ifs at h with hc
      obtain ⟨hlam, heps⟩ := hc
      have hlow := gB.lower L lam hL
      obtain ⟨hne, hpre⟩ := div_pre (P := P) (E := a.edeg) hbox gA.bd gB.bd hlow hlam rfl heps
      have hv : |ex.getD x 0 / ex.getD y 0| ≤
          ((I.getD x default).vb * P.T (dsub (I.getD x default).vdeg L) a.vdeg / lam : ℚ) *
            mono s a.vdeg := by
        have hs := hbox.pos
        have hlam' : (0 : ℝ) < lam := by exact_mod_cast hlam
        have hσL := mono_pos hs L
        have hvy : 0 < |ex.getD y 0| := lt_of_lt_of_le (by positivity) hlow
        have hvb : (0 : ℝ) ≤ (I.getD x default).vb := by exact_mod_cast gA.bd.vb_nonneg
        have h1 := le_T (P := P) hbox (dsub (I.getD x default).vdeg L) a.vdeg
        have hT0 := T_nonneg (P := P) hbox (dsub (I.getD x default).vdeg L) a.vdeg
        have hσV := mono_pos hs a.vdeg
        rw [mono_dsub hs] at h1
        rw [abs_div, div_le_iff₀ hvy]
        push_cast
        calc |ex.getD x 0| ≤ (I.getD x default).vb * mono s (I.getD x default).vdeg := gA.bd.value
          _ = (I.getD x default).vb * (mono s (I.getD x default).vdeg / mono s L) / lam *
              (lam * mono s L) := by field_simp
          _ ≤ (I.getD x default).vb * (P.T (dsub (I.getD x default).vdeg L) a.vdeg *
              mono s a.vdeg) / lam * |ex.getD y 0| := by
            gcongr
          _ = _ := by ring
      have := mk_sound hbox h hann hv hpre (r := .general)
        (x := P.fmt.round (fl.getD x 0 / fl.getD y 0)) (P.fmt.abs_round_sub_le _) (Or.inr rfl)
        (P.fmt.isFloat_round _) (gA.sign.div gB.sign) (by intro c hc; cases hc)
      exact ⟨this.1, hne, this.2⟩
    · simp at h
  | muladd x y z =>
    simp only [step] at h
    split_ifs at h with hxyz hc
    obtain ⟨hx, hy, hz⟩ := hxyz
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hQ1, hQ2⟩, hfit⟩ := hc
    have gA := hgood x hx
    have gB := hgood y hy
    have gC := hgood z hz
    set A := I.getD x default
    set B := I.getD y default
    set C := I.getD z default
    set Q := P.prodPre A B a.edeg
    have hQ := prodPre_sound (P := P) (E := a.edeg) hbox gA.bd gB.bd gA.cst gB.cst gA.isFloat
      gB.isFloat
    have hpv := abs_mul_le_vb hbox gA.bd.value gB.bd.value gA.bd.vb_nonneg gB.bd.vb_nonneg
    have hfin := finish_nonneg (P := P) hbox (E := a.edeg) (r := Q.2.2) hQ1 hQ2
    have hle := le_finish (P := P) (E := a.edeg) (r := Q.2.2) hQ1 hQ2
      (by exact_mod_cast eta_nonneg hbox a.edeg)
    -- the product, rounded or not, satisfies the bounds `Pr`
    have hPr : ∀ X : ℝ, |X - ex.getD x 0 * ex.getD y 0| ≤
        P.u * ((P.finish a.edeg Q.2.2 Q.1 Q.2.1).1 * |ex.getD x 0 * ex.getD y 0| +
          (P.finish a.edeg Q.2.2 Q.1 Q.2.1).2 * mono s a.edeg) →
        Bd P s (ex.getD x 0 * ex.getD y 0) X
          ⟨dadd A.vdeg B.vdeg, A.vb * B.vb, a.edeg, (P.finish a.edeg Q.2.2 Q.1 Q.2.1).1,
            (P.finish a.edeg Q.2.2 Q.1 Q.2.1).2, prodSign x y A B, none, none⟩ :=
      fun X hX => ⟨hpv, hX, mul_nonneg gA.bd.vb_nonneg gB.bd.vb_nonneg, hfin.1, hfin.2⟩
    have hraw : |fl.getD x 0 * fl.getD y 0 - ex.getD x 0 * ex.getD y 0| ≤
        P.u * ((P.finish a.edeg Q.2.2 Q.1 Q.2.1).1 * |ex.getD x 0 * ex.getD y 0| +
          (P.finish a.edeg Q.2.2 Q.1 Q.2.1).2 * mono s a.edeg) := by
      refine le_trans hQ.1 ?_
      have h1 : (Q.1 : ℝ) ≤ (P.finish a.edeg Q.2.2 Q.1 Q.2.1).1 := by exact_mod_cast hle.1
      have h2 : (Q.2.1 : ℝ) ≤ (P.finish a.edeg Q.2.2 Q.1 Q.2.1).2 := by exact_mod_cast hle.2
      have hσ := mono_pos hbox.pos a.edeg
      gcongr
    have hrnd := finish_sound (P := P) hbox (E := a.edeg) hQ1 hQ2 hQ.1 hQ.2.1
    have hv := abs_add_le_vb hbox (A := ⟨dadd A.vdeg B.vdeg, A.vb * B.vb, a.edeg, 0, 0, .any,
      none, none⟩) hpv gC.bd.value (mul_nonneg gA.bd.vb_nonneg gB.bd.vb_nonneg) gC.bd.vb_nonneg
      a.vdeg
    have hinner := abs_le_of_fits hbox (mul_nonneg gA.bd.vb_nonneg gB.bd.vb_nonneg) hQ1 hQ2 hpv
      hQ.1 hfit
    cases fused with
    | true =>
      have hS := sumPre_sound (P := P) (E := a.edeg) hbox (hPr _ hraw) gC.bd
        (prodSign_holds gA.sign gB.sign) gC.sign
      have := mk_sound hbox h hann hv hS.1 (r := .general)
        (x := P.fmt.round (fl.getD x 0 * fl.getD y 0 + fl.getD z 0)) (P.fmt.abs_round_sub_le _)
        (Or.inr rfl) (P.fmt.isFloat_round _) hS.2.1 (by intro c hc; cases hc)
      exact ⟨this.1, this.2⟩
    | false =>
      have hS := sumPre_sound (P := P) (E := a.edeg) hbox (hPr _ hrnd) gC.bd
        (prodSign_holds gA.sign gB.sign) gC.sign
      have := mk_sound hbox h hann hv hS.1 (r := .general)
        (x := P.fmt.round (P.fmt.round (fl.getD x 0 * fl.getD y 0) + fl.getD z 0))
        (P.fmt.abs_round_sub_le _) (Or.inr rfl) (P.fmt.isFloat_round _) hS.2.1
        (by intro c hc; cases hc)
      exact ⟨this.1, hinner, this.2⟩

theorem Good.snoc {s : List ℝ} {ex fl : List ℝ} {I : List Info} (hG : Good P s ex fl I) {v x : ℝ}
    {J : Info} (hw : WireGood P s v x J) : Good P s (ex ++ [v]) (fl ++ [x]) (I ++ [J]) := by
  obtain ⟨hlex, hlfl, hgood⟩ := hG
  refine ⟨by simp [hlex], by simp [hlfl], ?_⟩
  intro k hk
  simp only [List.length_append, List.length_singleton] at hk
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
  · have := hgood k hk
    simp only [List.getD_eq_getElem?_getD] at this ⊢
    rwa [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
      List.getElem?_append_left (by omega)]
  · simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega)]
    simp [hlex, hlfl, hw]

/-- The recursion is sound: when it succeeds and the annotations hold, every wire satisfies its
bounds and no instruction raises an exception. -/
theorem analyze_sound {s : List ℝ} (hbox : InBox P.lo P.hi s) (fused : Bool) :
    ∀ (prog : List (Instr × Ann)) (ex fl : List ℝ) (I J : List Info),
      Good P s ex fl I → P.analyze prog I = some J →
      (∀ k (hk : k < prog.length), AnnHolds s (prog[k]).2
        ((run Instr.exact (prog.map Prod.fst) ex).getD (ex.length + k) 0)) →
      Good P s (run Instr.exact (prog.map Prod.fst) ex)
        (run (Instr.float P.fmt fused) (prog.map Prod.fst) fl) J ∧
      AllSafe P.fmt fused (prog.map Prod.fst) fl
  | [], ex, fl, I, J, hG, h, _ => by
    simp only [analyze, Option.some.injEq] at h
    subst h
    exact ⟨hG, trivial⟩
  | (i, a) :: rest, ex, fl, I, J, hG, h, hann => by
    simp only [analyze] at h
    cases hs : P.step I i a with
    | none => simp [hs] at h
    | some J1 =>
      rw [hs] at h
      have ha0 := hann 0 (by simp)
      simp only [List.getElem_cons_zero, List.map_cons, Nat.add_zero] at ha0
      rw [getD_run_cons] at ha0
      obtain ⟨hw, hsafe⟩ := step_sound hbox hG hs ha0 fused
      have hG' := hG.snoc hw
      have hann' : ∀ k (hk : k < rest.length), AnnHolds s (rest[k]).2
          ((run Instr.exact (rest.map Prod.fst) (ex ++ [i.exact ex])).getD
            ((ex ++ [i.exact ex]).length + k) 0) := by
        intro k hk
        have := hann (k + 1) (by simp; omega)
        simp only [List.getElem_cons_succ, List.map_cons, run] at this
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using this
      obtain ⟨hG'', hsafe'⟩ := analyze_sound hbox fused rest _ _ _ J hG' h hann'
      exact ⟨hG'', hsafe, hsafe'⟩

end Params

/-- A straight-line program with the annotations of its instructions, the parameters of the
analysis, and the bounds of its inputs. -/
structure Spec where
  params : Params
  inputs : List Info
  prog : List (Instr × Ann)

namespace Spec

/-- The instructions of the program. -/
def instrs (S : Spec) : List Instr := S.prog.map Prod.fst

/-- The check that the recursion succeeds and that each listed output `(w, rho, kap, c, E)` has
relative and absolute error bounds at most `rho` and `kap` with the exponents `E`, and a total error
bound at most `c` in units of `u * mono s E`. -/
def check (S : Spec) (outs : List (ℕ × ℚ × ℚ × ℚ × List ℤ)) : Bool :=
  match S.params.analyze S.prog S.inputs with
  | some J => outs.all fun o =>
      decide (o.1 < J.length) && decide ((J.getD o.1 default).rho ≤ o.2.1) &&
      decide ((J.getD o.1 default).kap ≤ o.2.2.1) &&
      decide ((J.getD o.1 default).edeg = o.2.2.2.2) &&
      decide ((J.getD o.1 default).rho * (J.getD o.1 default).vb *
        S.params.T (J.getD o.1 default).vdeg o.2.2.2.2 + (J.getD o.1 default).kap ≤ o.2.2.2.1)
  | none => false

/-- The positions of the instructions whose annotations state facts about exact values. -/
def factsAt (S : Spec) (L : List ℕ) : Bool :=
  (List.range S.prog.length).all fun k => decide (k ∈ L) ||
    ((S.prog.getD k (.const 0, ⟨[], [], none, none⟩)).2.value.isNone &&
      (S.prog.getD k (.const 0, ⟨[], [], none, none⟩)).2.lower.isNone)

/-- The bounds of an input with the exponents `d`: `|x| ≤ mono s d`, computed exactly. -/
def inputInfo (d : List ℤ) : Info := ⟨d, 1, d, 0, 0, .any, none, none⟩

theorem wireGood_inputInfo {P : Params} {s : List ℝ} {d : List ℤ} {x : ℝ}
    (hx : |x| ≤ mono s d) (hf : P.fmt.IsFloat x) (hfin : |x| ≤ P.fmt.maxFinite) :
    WireGood P s x x (inputInfo d) where
  bd := ⟨by simpa [inputInfo] using hx, by simp [inputInfo], by simp [inputInfo],
    le_rfl, le_rfl⟩
  isFloat := hf
  finite := hfin
  sign := trivial
  cst := by intro c hc; cases hc
  lower := by intro L lam h; cases h

/-- An input bounded by its monomial, which stays below the largest finite number, satisfies the
bounds of `inputInfo`. -/
theorem wireGood_input {P : Params} {s : List ℝ} {d : List ℤ} {x : ℝ} (hx : |x| ≤ mono s d)
    (hd : mono s d ≤ P.fmt.maxFinite) (hf : P.fmt.IsFloat x) : WireGood P s x x (inputInfo d) :=
  wireGood_inputInfo hx hf (hx.trans hd)

/-- The soundness of a checked specification: the IEEE 754 evaluation of the program finishes
without exception and agrees with the rounded evaluation, and each listed output has the listed
error bounds, for fused and unfused multiply-adds alike. The hypotheses are that the scales lie in
their box, that the inputs satisfy their bounds, and that the annotations at the positions `L`
hold. -/
theorem sound (S : Spec) (outs : List (ℕ × ℚ × ℚ × ℚ × List ℤ)) (L : List ℕ)
    (hcheck : S.check outs = true) (hfacts : S.factsAt L = true) {s : List ℝ}
    (hbox : InBox S.params.lo S.params.hi s) {x : List ℝ} (hlen : x.length = S.inputs.length)
    (hin : ∀ k < S.inputs.length, WireGood S.params s (x.getD k 0) (x.getD k 0)
      (S.inputs.getD k default))
    (hann : ∀ k ∈ L, ∀ hk : k < S.prog.length, AnnHolds s (S.prog[k]).2
      ((run Instr.exact S.instrs x).getD (x.length + k) 0))
    (fused : Bool) :
    runIEEE S.params.fmt fused S.instrs x =
        some (run (Instr.float S.params.fmt fused) S.instrs x) ∧
      ∀ o ∈ outs, |(run (Instr.float S.params.fmt fused) S.instrs x).getD o.1 0 -
          (run Instr.exact S.instrs x).getD o.1 0| ≤
        S.params.u * (o.2.1 * |(run Instr.exact S.instrs x).getD o.1 0| +
          o.2.2.1 * mono s o.2.2.2.2) ∧
        |(run (Instr.float S.params.fmt fused) S.instrs x).getD o.1 0 -
          (run Instr.exact S.instrs x).getD o.1 0| ≤ S.params.u * (o.2.2.2.1 * mono s o.2.2.2.2) := by
  unfold check at hcheck
  cases hJ : S.params.analyze S.prog S.inputs with
  | none => simp [hJ] at hcheck
  | some J =>
    rw [hJ] at hcheck
    have hann' : ∀ k (hk : k < S.prog.length), AnnHolds s (S.prog[k]).2
        ((run Instr.exact (S.prog.map Prod.fst) x).getD (x.length + k) 0) := by
      intro k hk
      by_cases hkL : k ∈ L
      · exact hann k hkL hk
      · unfold factsAt at hfacts
        have := List.all_eq_true.1 hfacts k (List.mem_range.2 hk)
        simp only [hkL, decide_false, Bool.false_or, Bool.and_eq_true, Option.isNone_iff_eq_none]
          at this
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at this
        exact ⟨fun ν h => by simp [this.1] at h, fun L lam h => by simp [this.2] at h⟩
    obtain ⟨⟨_, _, hgood⟩, hsafe⟩ := Params.analyze_sound hbox fused S.prog x x S.inputs J
      ⟨hlen, hlen, hin⟩ hJ hann'
    refine ⟨runIEEE_eq_some hsafe, ?_⟩
    intro o ho
    have hc := List.all_eq_true.1 hcheck o ho
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨hlt, hrho⟩, hkap⟩, hedeg⟩, hbox'⟩ := hc
    have hbd := (hgood o.1 hlt).bd
    have hw := hbd.error
    have hval := hbd.value
    have hu := Params.u_pos (P := S.params)
    have hσ := mono_pos hbox.pos o.2.2.2.2
    rw [hedeg] at hw
    have h1 : ((J.getD o.1 default).rho : ℝ) ≤ o.2.1 := by exact_mod_cast hrho
    have h2 : ((J.getD o.1 default).kap : ℝ) ≤ o.2.2.1 := by exact_mod_cast hkap
    have h3 : (((J.getD o.1 default).rho * (J.getD o.1 default).vb *
        S.params.T (J.getD o.1 default).vdeg o.2.2.2.2 + (J.getD o.1 default).kap : ℚ) : ℝ) ≤
        o.2.2.2.1 := by exact_mod_cast hbox'
    have hT := Params.le_T (P := S.params) hbox (J.getD o.1 default).vdeg o.2.2.2.2
    have hr0 : (0 : ℝ) ≤ (J.getD o.1 default).rho := by exact_mod_cast hbd.rho_nonneg
    have hvb0 : (0 : ℝ) ≤ (J.getD o.1 default).vb := by exact_mod_cast hbd.vb_nonneg
    simp only [instrs] at *
    refine ⟨le_trans hw (by gcongr), le_trans hw ?_⟩
    push_cast at h3
    apply mul_le_mul_of_nonneg_left _ hu.le
    have hv' : |(run Instr.exact (List.map Prod.fst S.prog) x).getD o.1 0| ≤
        (J.getD o.1 default).vb * (S.params.T (J.getD o.1 default).vdeg o.2.2.2.2 *
          mono s o.2.2.2.2) := le_trans hval (mul_le_mul_of_nonneg_left hT hvb0)
    have := mul_le_mul_of_nonneg_left hv' hr0
    nlinarith

end Spec

end OpenTanuki.FloatingPoint
