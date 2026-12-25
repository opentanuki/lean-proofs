import OpenTanuki.Additivity.ExplicitPair.GraphAgreement
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.Width

/-!
# The explicit pair: the graph agreement lemma at the attachment layouts

The graph agreement lemma `OpenTanuki.Coding.graph_agreement` takes a finite arithmetic check,
`AgreementCheck.Check`, as a hypothesis. The width criterion `ProfileCheck.Layout.WidthCriterion`
is the same check written in integer arithmetic, and `ProfileCheck.widthCriterion_layouts`
verifies it by computation at the three attachment layouts. This module proves that the two
encodings agree and then states the graph agreement lemma at the signature nodes of the explicit
pair with the check discharged.

Both encodings start from a rank `ρ` and put `s₀ = ρ + κ`, `A = t - ρ`, `B = u - s₀`, `C = A - p`
and `N = t + p (s₀ - 1) - 1 + θ`. The check computes these differences in natural numbers, which
truncates them at zero, while the criterion computes them as integers. Both require `C > 0` and
`B ≥ 2`. Then `A`, `B` and `C` are not truncated, and neither is `N` once `s₀ ≥ 1`. The width `n`
enters through `n - 1`, which is not truncated once `n ≥ 1`. The combined weight bound `d₁(w)` is
used only at lengths `κ ≤ w < W`, where `W = min(t, s₀)`, and it contains the threshold `T(w + 1)`
of the prefix test. The encodings define `d₁(W)` differently, which is never used, and define
`T(w + 1)` differently only at `w + 1 < 2`, which needs `κ = 0`. So for `κ ≥ 1` and `n ≥ 1` the
check and the criterion are equivalent (`ProfileCheck.Layout.check_iff_widthCriterion`). For
`κ = 0` they can differ.

At attachment `i` the signature matrix has `t = t_i` rows and `p = n_i` columns, the local right
width is `u = u_i`, and the lemma asks for `n = 12` columns with the same right vector. At every
attachment the row space `U` has a `12 × u` basis matrix with entries algebraic over the base
field, so `κ = 12` and `θ = 0`. The layouts are

| attachment | `p` | `t` | `u` | `κ` | `θ` |
|---|---|---|---|---|---|
| 0 | 12 | 107 | 46 | 12 | 0 |
| 1 | 12 | 107 | 46 | 12 | 0 |
| 2 | 13 | 126 | 45 | 12 | 0 |

With them the check holds for every rank `ρ ≤ 26` (`Explicit.check_agreementLayout`). Hence the
graph agreement lemma at the layouts (`Explicit.graph_agreement_at_layout`) has only three
hypotheses besides the shape of the data. The entries of the matrix `M` are algebraically
independent. Every `12` columns of `U` are independent, and the entries of `U` are algebraic over
the base field, as they are when `U` has entries in it (`Explicit.graph_agreement_at_layout_fixed`).
The leakage matrix has rank at most `26` modulo `U`; this last hypothesis is left to the caller.
For other values of `κ` and `θ`, the lemma `Explicit.sig_graph_agreement_of_widthCriterion` takes
the width criterion itself as hypothesis.
-/

namespace OpenTanuki.Additivity.ExplicitPair

open Matrix OpenTanuki.Coding

namespace ProfileCheck

/-! ## Ceilings and the threshold -/

/-- The integer ceiling `ceilDivZ a h` is the ceiling of the rational number `a / h`. -/
theorem ceilDivZ_eq_ceil (a : ℤ) (h : ℕ) : ceilDivZ a h = ⌈(a : ℚ) / h⌉ := by
  have e : -((a : ℚ) / h) = ((-a : ℤ) : ℚ) / (h : ℚ) := by push_cast; ring
  rw [← neg_neg ((a : ℚ) / h), Int.ceil_neg, e, Rat.floor_intCast_div_natCast]
  rfl

/-- For natural numbers `a` and `m`, the integer ceiling `ceilDivZ a m` equals the natural number
`(a + m - 1) / m`. Both are `⌈a / m⌉` for `m > 0` and both vanish for `m = 0`. -/
theorem ceilDivZ_natCast (a m : ℕ) : ceilDivZ a m = ((a + m - 1) / m : ℕ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [ceilDivZ]
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  set q := (a + m - 1) / m with hq
  have hdm := Nat.div_add_mod (a + m - 1) m
  have hmod := Nat.mod_lt (a + m - 1) hm
  rw [← hq] at hdm
  generalize hP : m * q = P at hdm
  generalize (a + m - 1) % m = r at hdm hmod
  have hP' : (m : ℤ) * q = P := by exact_mod_cast hP
  have h1 : (a : ℤ) ≤ q * m := by
    have : a ≤ P := by omega
    rw [mul_comm, hP']
    exact_mod_cast this
  have h2 : (q : ℤ) * m - m < a := by
    have : P < a + m := by omega
    rw [mul_comm, hP']
    have : (P : ℤ) < a + m := by exact_mod_cast this
    linarith
  unfold ceilDivZ
  have h3 : -(q : ℤ) ≤ (-(a : ℤ)) / m := (Int.le_ediv_iff_mul_le hm').mpr (by linarith)
  have h4 : (-(a : ℤ)) / m < -(q : ℤ) + 1 := (Int.ediv_lt_iff_lt_mul hm').mpr (by linarith)
  omega

/-- The left fold of `max` over `g 2, …, g w`, started at `g 2`, is the largest value of `g` on
`[2, w]`. -/
theorem foldl_max_range' (g : ℕ → ℤ) {w : ℕ} (hw : 2 ≤ w) :
    ((List.range' 2 (w - 1)).map g).foldl max (g 2) =
      (Finset.Icc 2 w).sup' (Finset.nonempty_Icc.mpr hw) g := by
  induction w, hw using Nat.le_induction with
  | base => simp
  | succ w hw ih =>
    have e : w + 1 - 1 = (w - 1) + 1 := by omega
    have e' : 2 + 1 * (w - 1) = w + 1 := by omega
    rw [e, List.range'_concat, List.map_append, List.foldl_append, ih, e']
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    have key : ∀ (s : Finset ℕ) (hs : s = insert (w + 1) (Finset.Icc 2 w)) (H : s.Nonempty),
        s.sup' H g = g (w + 1) ⊔ (Finset.Icc 2 w).sup' (Finset.nonempty_Icc.mpr hw) g := by
      rintro s rfl H
      exact Finset.sup'_insert _ _
    rw [key _ (Finset.insert_Icc_right_eq_Icc_add_one (by omega)).symm, sup_comm]

namespace Layout

variable (L : Layout) {ρ : ℕ}

/-- The threshold `T(w)` of a layout agrees with the threshold of the prefix test for `w ≥ 2`,
provided the width `n` of the layout is positive. -/
theorem T_eq_prefixThreshold (hn : 1 ≤ L.n) {w : ℕ} (hw : 2 ≤ w) :
    L.T w = prefixThreshold L.p L.n L.κ L.θ w := by
  have key := foldl_max_range'
    (fun h : ℕ => ceilDivZ (min (w : ℤ) (h * ((L.n : ℤ) - 1)) - L.κ - 2 + L.θ) h) hw
  unfold Layout.T prefixThreshold
  simp only [hw, ↓reduceDIte]
  rw [key]
  congr 1
  refine Finset.sup'_congr _ rfl fun h _ => ?_
  rw [ceilDivZ_eq_ceil]
  congr 3
  push_cast [Nat.cast_sub hn]
  ring

/-! ## The arithmetic quantities in both encodings -/

/-- The number `A = t - ρ` of outside rows is not truncated when `ρ ≤ t`. -/
theorem natCast_A (h : ρ ≤ L.t) : (AgreementCheck.A L.t ρ : ℤ) = L.A ρ := by
  unfold AgreementCheck.A Layout.A
  omega

/-- The number `B = u - s₀` of unselected columns is not truncated when `s₀ ≤ u`. -/
theorem natCast_B (h : ρ + L.κ ≤ L.u) : (AgreementCheck.B L.u L.κ ρ : ℤ) = L.B ρ := by
  unfold AgreementCheck.B Layout.B Layout.s₀
  omega

/-- The excess `C = t - ρ - p` is not truncated when `ρ + p ≤ t`. -/
theorem natCast_C (h : ρ + L.p ≤ L.t) : (AgreementCheck.C L.t L.p ρ : ℤ) = L.C ρ := by
  unfold AgreementCheck.C Layout.C Layout.A
  omega

/-- The parameter budget `N = t + p (s₀ - 1) - 1 + θ` is not truncated when `t ≥ 1` and
`s₀ ≥ 1`. -/
theorem natCast_N (ht : 1 ≤ L.t) (hs : 1 ≤ ρ + L.κ) :
    (AgreementCheck.N L.t L.p L.κ L.θ ρ : ℤ) = L.N ρ := by
  unfold AgreementCheck.N Layout.N Layout.s₀
  have h1 : ((ρ + L.κ : ℕ) : ℤ) - 1 = ((ρ + L.κ - 1 : ℕ) : ℤ) := by omega
  rw [h1]
  generalize ρ + L.κ - 1 = m
  have h2 : 1 ≤ L.t + L.p * m := le_add_right ht
  push_cast [Nat.cast_sub h2]
  ring

/-- The group count `g₀(w) = ⌈w / (n - 1)⌉` is the same in both encodings when `n ≥ 1`. -/
theorem natCast_g₀ (hn : 1 ≤ L.n) (w : ℕ) : (AgreementCheck.g₀ L.n w : ℤ) = L.g₀ w := by
  unfold AgreementCheck.g₀ Layout.g₀
  have h : (L.n : ℤ) - 1 = ((L.n - 1 : ℕ) : ℤ) := by omega
  rw [h, ceilDivZ_natCast]

/-- The group count `g₁(w) = ⌈(w + 1) / (n - 1)⌉` is the same in both encodings when `n ≥ 1`. -/
theorem natCast_g₁ (hn : 1 ≤ L.n) (w : ℕ) : (AgreementCheck.g₁ L.n w : ℤ) = L.g₁ w := by
  unfold AgreementCheck.g₁ Layout.g₁
  have h : (L.n : ℤ) - 1 = ((L.n - 1 : ℕ) : ℤ) := by omega
  have h' : (w : ℤ) + 1 = ((w + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [h, h', ceilDivZ_natCast]

/-- The overlap bound `d₀(w) = C - ⌊(C - 1) / g₁(w)⌋` is the same in both encodings when `n ≥ 1`
and `C > 0`. -/
theorem natCast_d₀ (hn : 1 ≤ L.n) (hC : ρ + L.p < L.t) (w : ℕ) :
    (AgreementCheck.d₀ L.t L.p L.n ρ w : ℤ) = L.d₀ ρ w := by
  unfold AgreementCheck.d₀ Layout.d₀
  have hC1 : 1 ≤ AgreementCheck.C L.t L.p ρ := by unfold AgreementCheck.C; omega
  have hle : (AgreementCheck.C L.t L.p ρ - 1) / AgreementCheck.g₁ L.n w ≤
      AgreementCheck.C L.t L.p ρ := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  rw [Nat.cast_sub hle, Int.natCast_div, Nat.cast_sub hC1, natCast_C L hC.le, natCast_g₁ L hn]
  rfl

/-- The combined bound `d₁(w)` is the same in both encodings at every length `1 ≤ w < W`, when
`n ≥ 1` and `C > 0`. -/
theorem d₁_eq (hn : 1 ≤ L.n) (hC : ρ + L.p < L.t) {w : ℕ} (hw : 1 ≤ w) (hwW : w < L.W ρ) :
    AgreementCheck.d₁ L.t L.p L.n L.κ L.θ ρ w = L.d₁ ρ w := by
  unfold AgreementCheck.d₁ Layout.d₁
  simp only [show w < AgreementCheck.W L.t L.κ ρ from hwW, ↓reduceIte]
  rw [natCast_C L hC.le, natCast_d₀ L hn hC, natCast_A L (by omega),
    T_eq_prefixThreshold L hn (by omega : 2 ≤ w + 1)]

/-- The prefix cost `B C - max(0, B - g₀(w)) (C - d) + p w` is the same in both encodings when
`n ≥ 1`, `ρ + p ≤ t` and `s₀ ≤ u`. -/
theorem cost_eq (hn : 1 ≤ L.n) (hC : ρ + L.p ≤ L.t) (hB : ρ + L.κ ≤ L.u) (w : ℕ) (d : ℤ) :
    AgreementCheck.cost L.t L.u L.p L.n L.κ ρ w d = L.E ρ d w := by
  unfold AgreementCheck.cost Layout.E
  rw [natCast_B L hB, natCast_C L hC, natCast_g₀ L hn]

/-! ## The bridge -/

/-- The check of the graph agreement lemma and the width criterion are the same condition. Let
`L` be a layout with `p` signature columns, width `n ≥ 1`, `t` rows, local right width `u`, a row
space of dimension `κ ≥ 1` and `θ` parameters, and let `ρ` be a rank. Then
`AgreementCheck.Check t u p n κ θ ρ` holds if and only if the width criterion of `L` holds for
`ρ`. -/
theorem check_iff_widthCriterion (hκ : 1 ≤ L.κ) (hn : 1 ≤ L.n) :
    AgreementCheck.Check L.t L.u L.p L.n L.κ L.θ ρ ↔ L.WidthCriterion ρ := by
  rw [widthCriterion_iff]
  have hW : AgreementCheck.W L.t L.κ ρ = L.W ρ := rfl
  constructor
  · rintro ⟨hC, hB, hBC, w₁, hκw, hwW, h1, h2⟩
    have hC' : ρ + L.p < L.t := by unfold AgreementCheck.C at hC; omega
    have hB' : ρ + L.κ + 2 ≤ L.u := by unfold AgreementCheck.B at hB; omega
    have eC := natCast_C L hC'.le
    have eB := natCast_B L (by omega : ρ + L.κ ≤ L.u)
    have eN := natCast_N L (by omega : 1 ≤ L.t) (by omega : 1 ≤ ρ + L.κ)
    refine ⟨by rw [← eC]; exact_mod_cast hC, by rw [← eB]; exact_mod_cast hB,
      by rw [← eN, ← eB, ← eC]; exact_mod_cast hBC, w₁, hκw, hW ▸ hwW, ?_, fun w hκ' hw => ?_⟩
    · rw [← eN, ← cost_eq L hn hC'.le (by omega), ← natCast_d₀ L hn hC']
      exact h1
    · rw [← eN, ← cost_eq L hn hC'.le (by omega), ← d₁_eq L hn hC' (by omega) (by omega)]
      exact h2 w hκ' hw
  · rintro ⟨hC, hB, hBC, w₁, hκw, hwW, h1, h2⟩
    have hC' : ρ + L.p < L.t := by unfold Layout.C Layout.A at hC; omega
    have hB' : ρ + L.κ + 2 ≤ L.u := by unfold Layout.B Layout.s₀ at hB; omega
    have eC := natCast_C L hC'.le
    have eB := natCast_B L (by omega : ρ + L.κ ≤ L.u)
    have eN := natCast_N L (by omega : 1 ≤ L.t) (by omega : 1 ≤ ρ + L.κ)
    refine ⟨by unfold AgreementCheck.C; omega, by unfold AgreementCheck.B; omega,
      by rw [← eN, ← eB, ← eC] at hBC; exact_mod_cast hBC, w₁, hκw, hW ▸ hwW, ?_,
      fun w hκ' hw => ?_⟩
    · rw [eN, cost_eq L hn hC'.le (by omega), natCast_d₀ L hn hC']
      exact h1
    · rw [eN, cost_eq L hn hC'.le (by omega), d₁_eq L hn hC' (by omega) (by omega)]
      exact h2 w hκ' hw

/-- The width criterion implies the check of the graph agreement lemma, for a layout with
`κ ≥ 1` and `n ≥ 1`. -/
theorem WidthCriterion.check (hκ : 1 ≤ L.κ) (hn : 1 ≤ L.n) (h : L.WidthCriterion ρ) :
    AgreementCheck.Check L.t L.u L.p L.n L.κ L.θ ρ :=
  (check_iff_widthCriterion L hκ hn).mpr h

end Layout

end ProfileCheck

/-! ## The check at the attachment layouts -/

namespace Explicit

open ProfileCheck

universe u

/-- The layout of attachment `i`: `p = n_i` signature columns, width `12`, `t = t_i` rows, local
right width `u = u_i`, and a row space of dimension `κ = 12` with `θ = 0` parameters. -/
def agreementLayout (i : Fin 3) : Layout :=
  ⟨explicitShape.n i, 12, explicitShape.t i, width i, 12, 0⟩

/-- The layouts of the three attachments are the layouts of `ProfileCheck.layouts`. -/
theorem agreementLayout_eq :
    [agreementLayout 0, agreementLayout 1, agreementLayout 2] = layouts := rfl

/-- The width criterion of the layout of attachment `i` holds for every rank `ρ ≤ 26`. -/
theorem widthCriterion_agreementLayout (i : Fin 3) {ρ : ℕ} (hρ : ρ ≤ 26) :
    (agreementLayout i).WidthCriterion ρ := by
  fin_cases i
  · exact widthCriterion_attachment₀ ρ hρ
  · exact widthCriterion_attachment₁ ρ hρ
  · exact widthCriterion_attachment₂ ρ hρ

/-- The check of the graph agreement lemma at the attachment layouts. For every attachment `i` and
every rank `ρ ≤ 26`, the check holds with `t = t_i` rows, local right width `u = u_i`, `p = n_i`
signature columns, `n = 12` agreeing columns, and a row space of dimension `κ = 12` with `θ = 0`
parameters. -/
theorem check_agreementLayout (i : Fin 3) {ρ : ℕ} (hρ : ρ ≤ 26) :
    AgreementCheck.Check (explicitShape.t i) (width i) (explicitShape.n i) 12 12 0 ρ :=
  (widthCriterion_agreementLayout i hρ).check (agreementLayout i) (by show 1 ≤ 12; norm_num)
    (by show 1 ≤ 12; norm_num)

/-! ## The graph agreement lemma at the layouts -/

/-- The graph agreement lemma at the signature nodes of attachment `i`, with the width criterion
as hypothesis. Let `k ⊆ K` be fields of characteristic zero, and let `M` be a `t × u` matrix over
`K` whose entries are algebraically independent over `k`, where `t = t_i` and `u = u_i`. Let `U`
be a `κ × u` matrix over `K` in which every `κ` columns are linearly independent and whose entries
generate a field of transcendence degree at most `θ` over `k`, with `2 ≤ n ≤ u` and
`n - 1 ≤ κ ≤ u`. Let `r_c ∈ K^p` and `l ∈ K^t` be arbitrary, with `p = n_i`, and let
`E_bc = M_bc (V_b r_c - l_b)` be the leakage matrix. If the width criterion of the layout
`(p, n, t, u, κ, θ)` holds for the rank `ρ` of `E` modulo the row space of `U`, then some `n`
columns have the same right vector. -/
theorem sig_graph_agreement_of_widthCriterion {k : Type*} {K : Type u} [Field k] [CharZero k]
    [Field K] [CharZero K] [Algebra k K] [DecidableEq K] (i : Fin 3) {n κ θ : ℕ} (hn : 2 ≤ n)
    (hnu : n ≤ width i) (hκn : n - 1 ≤ κ) (hκu : κ ≤ width i)
    (M : Matrix (Fin (explicitShape.t i)) (Fin (width i)) K)
    (hM : AlgebraicIndependent k (fun q : Fin (explicitShape.t i) × Fin (width i) => M q.1 q.2))
    (U : Matrix (Fin κ) (Fin (width i)) K)
    (hU : ∀ e : Fin κ → Fin (width i), Function.Injective e → (U.submatrix id e).det ≠ 0)
    (hθ : Algebra.trdeg k (IntermediateField.adjoin k
      (Set.range fun q : Fin κ × Fin (width i) => U q.1 q.2)) ≤ θ)
    (r : Fin (width i) → Fin (explicitShape.n i) → K) (l : Fin (explicitShape.t i) → K)
    (hwidth : Layout.WidthCriterion ⟨explicitShape.n i, n, explicitShape.t i, width i, κ, θ⟩
      ((Matrix.fromRows (Matrix.of fun b c => M b c * (((explicitParamsIn K).V i *ᵥ r c) b - l b))
        U).rank - κ)) :
    ∃ c, n ≤ (Finset.univ.filter fun c' => r c' = r c).card :=
  sig_graph_agreement i hn hnu hκn hκu M hM U hU hθ r l
    (hwidth.check _ (by show 1 ≤ κ; omega) (by show 1 ≤ n; omega))

/-- The graph agreement lemma at the attachment layouts. Let `k ⊆ K` be fields of characteristic
zero and `i` an attachment, with `t = t_i` signature rows, `p = n_i` signature columns and local
right width `u = u_i`. Let `M` be a `t × u` matrix over `K` whose entries are algebraically
independent over `k`. Let `U` be a `12 × u` matrix over `K` in which every `12` columns are
linearly independent and whose entries generate a field of transcendence degree zero over `k`.
Let `r_c ∈ K^p` and `l ∈ K^t` be arbitrary, and let `E_bc = M_bc (V_b r_c - l_b)` be the leakage
matrix. If `E` has rank at most `26` modulo the row space of `U`, then some `12` columns have the
same right vector. -/
theorem graph_agreement_at_layout {k : Type*} {K : Type u} [Field k] [CharZero k] [Field K]
    [CharZero K] [Algebra k K] [DecidableEq K] (i : Fin 3)
    (M : Matrix (Fin (explicitShape.t i)) (Fin (width i)) K)
    (hM : AlgebraicIndependent k (fun q : Fin (explicitShape.t i) × Fin (width i) => M q.1 q.2))
    (U : Matrix (Fin 12) (Fin (width i)) K)
    (hU : ∀ e : Fin 12 → Fin (width i), Function.Injective e → (U.submatrix id e).det ≠ 0)
    (hθ : Algebra.trdeg k (IntermediateField.adjoin k
      (Set.range fun q : Fin 12 × Fin (width i) => U q.1 q.2)) ≤ 0)
    (r : Fin (width i) → Fin (explicitShape.n i) → K) (l : Fin (explicitShape.t i) → K)
    (hρ : (Matrix.fromRows
        (Matrix.of fun b c => M b c * (((explicitParamsIn K).V i *ᵥ r c) b - l b)) U).rank - 12 ≤
      26) :
    ∃ c, 12 ≤ (Finset.univ.filter fun c' => r c' = r c).card :=
  sig_graph_agreement i (θ := 0) (by norm_num) (by fin_cases i <;> decide) (by norm_num)
    (by fin_cases i <;> decide) M hM U hU (by exact_mod_cast hθ) r l (check_agreementLayout i hρ)

/-- The graph agreement lemma at the attachment layouts, for a fixed row space. Let `k ⊆ K` be
fields of characteristic zero and `i` an attachment, with `t = t_i` signature rows, `p = n_i`
signature columns and local right width `u = u_i`. Let `M` be a `t × u` matrix over `K` whose
entries are algebraically independent over `k`. Let `U` be a `12 × u` matrix over `k` in which
every `12` columns are linearly independent. Let `r_c ∈ K^p` and `l ∈ K^t` be arbitrary, and let
`E_bc = M_bc (V_b r_c - l_b)` be the leakage matrix. If `E` has rank at most `26` modulo the row
space of `U`, then some `12` columns have the same right vector. -/
theorem graph_agreement_at_layout_fixed {k : Type*} {K : Type u} [Field k] [CharZero k] [Field K]
    [CharZero K] [Algebra k K] [DecidableEq K] (i : Fin 3)
    (M : Matrix (Fin (explicitShape.t i)) (Fin (width i)) K)
    (hM : AlgebraicIndependent k (fun q : Fin (explicitShape.t i) × Fin (width i) => M q.1 q.2))
    (U : Matrix (Fin 12) (Fin (width i)) k)
    (hU : ∀ e : Fin 12 → Fin (width i), Function.Injective e → (U.submatrix id e).det ≠ 0)
    (r : Fin (width i) → Fin (explicitShape.n i) → K) (l : Fin (explicitShape.t i) → K)
    (hρ : (Matrix.fromRows
        (Matrix.of fun b c => M b c * (((explicitParamsIn K).V i *ᵥ r c) b - l b))
        (U.map (algebraMap k K))).rank - 12 ≤ 26) :
    ∃ c, 12 ≤ (Finset.univ.filter fun c' => r c' = r c).card := by
  refine graph_agreement_at_layout i M hM (U.map (algebraMap k K)) (fun e he => ?_) ?_ r l hρ
  · rw [show (U.map (algebraMap k K)).submatrix id e = (U.submatrix id e).map (algebraMap k K)
      from rfl, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero _).mpr (hU e he)
  · have hS : IntermediateField.adjoin k (Set.range fun q : Fin 12 × Fin (width i) =>
        (U.map (algebraMap k K)) q.1 q.2) = ⊥ := by
      rw [IntermediateField.adjoin_eq_bot_iff]
      rintro _ ⟨q, rfl⟩
      exact IntermediateField.algebraMap_mem _ _
    rw [hS]
    have : Algebra.IsAlgebraic k (⊥ : IntermediateField k K) := Algebra.IsAlgebraic.of_finite _ _
    exact le_of_eq _root_.trdeg_eq_zero

end Explicit

end OpenTanuki.Additivity.ExplicitPair
