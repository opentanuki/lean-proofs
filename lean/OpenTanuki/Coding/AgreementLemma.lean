import OpenTanuki.Coding.PivotReconstruction
import Mathlib.Data.Fin.Tuple.Sort

/-! The graph agreement lemma for generic leakage matrices.

Let `k ⊆ K` be fields and let `ζ_b ∈ k` (`b < t`) be distinct matching nodes in `K` for degree
less than `p ≤ t` and at most `u` polynomials. Write `V_b x` for the value at `ζ_b` of the
polynomial with coefficient vector `x ∈ K^p`. Let `M` be a `t × u` matrix over `K` whose entries
are algebraically independent over `k`. Let `U` be a `κ × u` matrix over `K` in which every `κ`
columns are linearly independent, and whose entries generate a field of transcendence degree at
most `θ` over `k`. The right vectors `r_c ∈ K^p` and left values `l_b ∈ K` are arbitrary, and
`E_bc = M_bc (V_b r_c - l_b)` is the leakage matrix. Let `ρ` be the rank of `E` modulo the row
space of `U`, and put `s₀ = ρ + κ`, `A = t - ρ`, `B = u - s₀`, `C = A - p` and
`N = t + p (s₀ - 1) - 1 + θ`. The lemma states that a finite arithmetic check on these numbers
forces `n` columns with the same right vector.

The check uses the threshold `T(w)` of the prefix test, the group counts `g₀(w) = ⌈w / (n - 1)⌉`
and `g₁(w) = ⌈(w + 1) / (n - 1)⌉`, the weight bound `d₀(w) = C - ⌊(C - 1) / g₁(w)⌋`, the bound
`d₁(w) = min(C, max(d₀(w), A - T(w + 1) + 1))` for `w < W = min(t, s₀)` and `d₁(W) = d₀(W)`, and
the prefix cost `B C - max(0, B - g₀(w)) (C - d) + p w`. It requires `C > 0`, `B ≥ 2`, `B C > N`,
and a length `w₁ ∈ [κ, W]` whose prefix cost with `d₀(w₁)` exceeds `N`, while every shorter
length `w ∈ [κ, w₁)` has prefix cost with `d₁(w)` exceeding `N`. The prefix cost with `d₀` is
nondecreasing in `w`, so the check covers every length.

The proof assumes that every group has at most `n - 1` columns. Choose `ρ` rows of `E` that
complete the rows of `U` to a basis of the row space, call the other `A` rows the outside rows,
and sort the columns by their numbers of outside mismatches. Let `w` be the longest prefix in
`[κ, W]` accepted by the prefix test, with `κ` accepted unconditionally. Its columns are
independent in the stack, so they extend to `s₀` pivot columns. If every unselected column has at
least `C` mismatches, the reconstruction count gives `B C ≤ N`. Otherwise let `d < C` be the least
number of mismatches of an unselected column. The prefix columns have at most `d` mismatches, so
the reconstruction count gives `B d + g (A - d) + p (w - g) ≤ N` for the number `g ≥ g₀(w)` of
groups in the prefix. The overlap bound on the outside rows, applied to `g₁(w)` groups among the
prefix and one unselected column, gives `d ≥ d₀(w)`, and the failure of the test at `w + 1` gives
`d ≥ A - T(w + 1) + 1` when `w < W`. Hence the prefix cost with `d₁(w)` is at most `N`, against
the check. -/

open Module Matrix Cardinal

namespace OpenTanuki.Coding

/-! ## The arithmetic of the width check -/

namespace AgreementCheck

variable (t u p n κ θ ρ : ℕ)

/-- The number `A = t - ρ` of outside rows. -/
def A : ℕ := t - ρ

/-- The number `B = u - s₀` of unselected columns, with `s₀ = ρ + κ`. -/
def B : ℕ := u - (ρ + κ)

/-- The excess `C = A - p`. -/
def C : ℕ := t - ρ - p

/-- The parameter budget `N = t + p (s₀ - 1) - 1 + θ`. -/
def N : ℕ := t + p * (ρ + κ - 1) - 1 + θ

/-- The cap `W = min(t, s₀)` on prefix lengths. -/
def W : ℕ := min t (ρ + κ)

/-- The least number `g₀(w) = ⌈w / (n - 1)⌉` of groups among `w` columns. -/
def g₀ (w : ℕ) : ℕ := (w + (n - 1) - 1) / (n - 1)

/-- The least number `g₁(w) = ⌈(w + 1) / (n - 1)⌉` of groups among `w + 1` columns. -/
def g₁ (w : ℕ) : ℕ := (w + 1 + (n - 1) - 1) / (n - 1)

/-- The overlap bound on the least weight: `d₀(w) = C - ⌊(C - 1) / g₁(w)⌋`. -/
def d₀ (w : ℕ) : ℕ := C t p ρ - (C t p ρ - 1) / g₁ n w

/-- The combined bound `d₁(w) = min(C, max(d₀(w), A - T(w + 1) + 1))` for `w < W`, and
`d₁(W) = d₀(W)`. -/
noncomputable def d₁ (w : ℕ) : ℤ :=
  if w < W t κ ρ then
    min (C t p ρ : ℤ) (max (d₀ t p n ρ w : ℤ) (A t ρ - prefixThreshold p n κ θ (w + 1) + 1))
  else d₀ t p n ρ w

/-- The prefix cost `B C - max(0, B - g₀(w)) (C - d) + p w`. -/
def cost (w : ℕ) (d : ℤ) : ℤ :=
  (B u κ ρ : ℤ) * C t p ρ - max 0 ((B u κ ρ : ℤ) - g₀ n w) * ((C t p ρ : ℤ) - d) + p * w

/-- The width check for rank `ρ` modulo `U`: `C > 0`, `B ≥ 2`, `B C > N`, and some length
`w₁ ∈ [κ, W]` has prefix cost with `d₀(w₁)` exceeding `N`, while every shorter length
`w ∈ [κ, w₁)` has prefix cost with `d₁(w)` exceeding `N`. -/
def Check : Prop :=
  0 < C t p ρ ∧ 2 ≤ B u κ ρ ∧ N t p κ θ ρ < B u κ ρ * C t p ρ ∧
    ∃ w₁, κ ≤ w₁ ∧ w₁ ≤ W t κ ρ ∧ (N t p κ θ ρ : ℤ) < cost t u p n κ ρ w₁ (d₀ t p n ρ w₁) ∧
      ∀ w, κ ≤ w → w < w₁ → (N t p κ θ ρ : ℤ) < cost t u p n κ ρ w (d₁ t p n κ θ ρ w)

variable {t u p n κ θ ρ}

theorem g₀_mono {w w' : ℕ} (h : w ≤ w') : g₀ n w ≤ g₀ n w' :=
  Nat.div_le_div_right (by omega)

theorem g₁_mono {w w' : ℕ} (h : w ≤ w') : g₁ n w ≤ g₁ n w' :=
  Nat.div_le_div_right (by omega)

theorem d₀_le_C (w : ℕ) : d₀ t p n ρ w ≤ C t p ρ := Nat.sub_le _ _

theorem d₀_mono {w w' : ℕ} (hn : 2 ≤ n) (h : w ≤ w') : d₀ t p n ρ w ≤ d₀ t p n ρ w' := by
  unfold d₀
  have hg : 1 ≤ g₁ n w := by
    unfold g₁
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have h1 : (C t p ρ - 1) / g₁ n w' ≤ (C t p ρ - 1) / g₁ n w :=
    Nat.div_le_div_left (g₁_mono h) hg
  have h2 : (C t p ρ - 1) / g₁ n w ≤ C t p ρ := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  omega

/-- The prefix cost with `d₀` is nondecreasing in the length. -/
theorem cost_d₀_mono {w w' : ℕ} (hn : 2 ≤ n) (h : w ≤ w') :
    cost t u p n κ ρ w (d₀ t p n ρ w) ≤ cost t u p n κ ρ w' (d₀ t p n ρ w') := by
  unfold cost
  have hg := g₀_mono (n := n) h
  have hd := d₀_mono (t := t) (p := p) (ρ := ρ) hn h
  have hdC := d₀_le_C (t := t) (p := p) (n := n) (ρ := ρ) w'
  have h1 : max 0 ((B u κ ρ : ℤ) - g₀ n w') ≤ max 0 ((B u κ ρ : ℤ) - g₀ n w) :=
    max_le_max le_rfl (by omega)
  have h2 : (0 : ℤ) ≤ max 0 ((B u κ ρ : ℤ) - g₀ n w') := le_max_left _ _
  have h3 : ((C t p ρ : ℤ) - d₀ t p n ρ w') ≤ (C t p ρ : ℤ) - d₀ t p n ρ w := by omega
  have h4 : (0 : ℤ) ≤ (C t p ρ : ℤ) - d₀ t p n ρ w' := by omega
  have h5 : max 0 ((B u κ ρ : ℤ) - g₀ n w') * ((C t p ρ : ℤ) - d₀ t p n ρ w') ≤
      max 0 ((B u κ ρ : ℤ) - g₀ n w) * ((C t p ρ : ℤ) - d₀ t p n ρ w) :=
    mul_le_mul h1 h3 h4 ((le_max_left _ _).trans h1)
  have h6 : (p : ℤ) * w ≤ p * w' := by exact_mod_cast Nat.mul_le_mul_left _ h
  linarith

theorem d₀_le_d₁ (w : ℕ) : (d₀ t p n ρ w : ℤ) ≤ d₁ t p n κ θ ρ w := by
  unfold d₁
  split_ifs
  · exact le_min (by exact_mod_cast d₀_le_C w) (le_max_left _ _)
  · exact le_rfl

/-- The check covers every length: under the check, every `w ∈ [κ, W]` has prefix cost with
`d₁(w)` exceeding `N`. -/
theorem Check.cost_gt (hn : 2 ≤ n) (h : Check t u p n κ θ ρ) {w : ℕ} (hκw : κ ≤ w) :
    (N t p κ θ ρ : ℤ) < cost t u p n κ ρ w (d₁ t p n κ θ ρ w) := by
  obtain ⟨-, -, -, w₁, -, -, hw₁, hlt⟩ := h
  rcases lt_or_ge w w₁ with hww | hww
  · exact hlt w hκw hww
  · refine hw₁.trans_le ((cost_d₀_mono hn hww).trans ?_)
    unfold cost
    have h1 : (0 : ℤ) ≤ max 0 ((B u κ ρ : ℤ) - g₀ n w) := le_max_left _ _
    have h2 := d₀_le_d₁ (t := t) (p := p) (n := n) (κ := κ) (θ := θ) (ρ := ρ) w
    nlinarith

/-- At least `g₀(w)` groups: `w` columns in groups of at most `n - 1` form at least
`⌈w / (n - 1)⌉` groups. -/
theorem g₀_le {w g : ℕ} (hn : 2 ≤ n) (h : w ≤ g * (n - 1)) : g₀ n w ≤ g := by
  unfold g₀
  rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
  have : g * (n - 1) + (n - 1 - 1) = (n - 1) * g + (n - 1 - 1) := by ring
  omega

theorem g₁_le {w g : ℕ} (hn : 2 ≤ n) (h : w + 1 ≤ g * (n - 1)) : g₁ n w ≤ g := by
  unfold g₁
  rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
  have : g * (n - 1) + (n - 1 - 1) = (n - 1) * g + (n - 1 - 1) := by ring
  omega

theorem two_le_g₁ {w : ℕ} (hn : 2 ≤ n) (hw : n - 1 ≤ w) : 2 ≤ g₁ n w := by
  unfold g₁
  rw [Nat.le_div_iff_mul_le (by omega)]
  omega

/-- The overlap bound gives `d ≥ d₀(w)`: if `g₁(w)` groups each have at least `A - d` matching
rows among the `A` outside rows, and their overlap is at most `(g₁ - 1) p - 1`, then
`d ≥ C - ⌊(C - 1) / g₁⌋`. -/
theorem d₀_le_of_overlap {w d g : ℕ} (hg : g₁ n w ≤ g) (hg1 : 1 ≤ g₁ n w) (hdC : d ≤ C t p ρ)
    (hpA : p ≤ A t ρ)
    (hov : g₁ n w * (A t ρ - d) + 1 ≤ A t ρ + (g₁ n w - 1) * p) : d₀ t p n ρ w ≤ d := by
  have _ := hg
  unfold d₀
  have hC : C t p ρ = A t ρ - p := rfl
  set G := g₁ n w
  have hA : A t ρ - d = (C t p ρ - d) + p := by rw [hC] at hdC ⊢; omega
  rw [hA] at hov
  have e1 : G * ((C t p ρ - d) + p) = G * (C t p ρ - d) + G * p := by ring
  have e2 : (G - 1) * p + p = G * p := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hg1]
  have h1 : (C t p ρ - d) * G ≤ C t p ρ - 1 := by
    rw [Nat.mul_comm]
    have : A t ρ = C t p ρ + p := by rw [hC]; omega
    omega
  have h2 : C t p ρ - d ≤ (C t p ρ - 1) / G := (Nat.le_div_iff_mul_le (by omega)).mpr h1
  omega

/-- The prefix cost with `d₁(w)` bounds the left side of the cost comparison. -/
theorem cost_le {w g : ℕ} {d : ℕ} (hg₀ : g₀ n w ≤ g) (hgw : g ≤ w) (hd₁ : d₁ t p n κ θ ρ w ≤ d)
    (hdC : d ≤ C t p ρ) (hpA : p ≤ A t ρ) :
    cost t u p n κ ρ w (d₁ t p n κ θ ρ w) ≤
      (B u κ ρ * d + g * (A t ρ - d) + p * (w - g) : ℕ) := by
  unfold cost
  have hpA' : p ≤ t - ρ := hpA
  have hC : (C t p ρ : ℤ) = A t ρ - p := by unfold C A; omega
  have hdA : d ≤ A t ρ := by unfold C at hdC; unfold A; omega
  push_cast [Nat.cast_sub hdA, Nat.cast_sub hgw]
  have h1 : ((B u κ ρ : ℤ) - g) * ((C t p ρ : ℤ) - d) ≤
      max 0 ((B u κ ρ : ℤ) - g₀ n w) * ((C t p ρ : ℤ) - d₁ t p n κ θ ρ w) := by
    have hCd : (0 : ℤ) ≤ (C t p ρ : ℤ) - d := by omega
    have hCd1 : (C t p ρ : ℤ) - d ≤ (C t p ρ : ℤ) - d₁ t p n κ θ ρ w := by linarith
    have hBg : (B u κ ρ : ℤ) - g ≤ max 0 ((B u κ ρ : ℤ) - g₀ n w) :=
      le_max_of_le_right (by omega)
    rcases le_or_gt ((B u κ ρ : ℤ) - g) 0 with hneg | hpos
    · have : ((B u κ ρ : ℤ) - g) * ((C t p ρ : ℤ) - d) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hneg hCd
      have : 0 ≤ max 0 ((B u κ ρ : ℤ) - g₀ n w) * ((C t p ρ : ℤ) - d₁ t p n κ θ ρ w) :=
        mul_nonneg (le_max_left _ _) (hCd.trans hCd1)
      linarith
    · exact mul_le_mul hBg hCd1 hCd (le_max_left _ _)
  rw [hC] at h1 ⊢
  nlinarith

end AgreementCheck

/-! ## Choosing the stack rows and the pivot columns -/

section Pivots

variable {K : Type*} [Field K]

/-- Stack rows. Let `F` be a matrix whose rows indexed by `Fin κ` are linearly independent. Then
some set `R₀` of the other rows completes them to a basis of the row space: the rows in `R₀` and
the last `κ` rows are linearly independent, span every row of `F`, and number `rank F`. -/
theorem exists_stack_rows {t κ u : ℕ} (F : Matrix (Fin t ⊕ Fin κ) (Fin u) K)
    (hU : LinearIndependent K fun i : Fin κ => F (Sum.inr i)) :
    ∃ R₀ : Finset (Fin t), R₀.card + κ = F.rank ∧
      LinearIndependent K (fun i : R₀ ⊕ Fin κ => F (Sum.map Subtype.val id i)) ∧
      ∀ j, F j ∈ Submodule.span K
        (Set.range fun i : R₀ ⊕ Fin κ => F (Sum.map Subtype.val id i)) := by
  classical
  have hs : LinearIndepOn K F (Set.range Sum.inr) :=
    (linearIndepOn_range_iff Sum.inr_injective F).mpr hU
  obtain ⟨b, -, hsb, hspan, hb⟩ := exists_linearIndepOn_extension hs (Set.subset_univ _)
  set R₀ : Finset (Fin t) := Finset.univ.filter fun b₀ => Sum.inl b₀ ∈ b
  let φ : R₀ ⊕ Fin κ → b := fun i => ⟨Sum.map Subtype.val id i, by
    rcases i with b₀ | i
    · exact (Finset.mem_filter.mp b₀.2).2
    · exact hsb ⟨i, rfl⟩⟩
  have hφ : Function.Injective φ := by
    intro i j h
    have h' := congrArg Subtype.val h
    simp only [φ] at h'
    rcases i with b₀ | i <;> rcases j with b₁ | j
    · simp only [Sum.map_inl, Sum.inl.injEq] at h'
      exact congrArg Sum.inl (Subtype.ext h')
    · simp at h'
    · simp at h'
    · simp only [Sum.map_inr, id, Sum.inr.injEq] at h'
      exact congrArg Sum.inr h'
  have hli : LinearIndependent K (fun i : R₀ ⊕ Fin κ => F (Sum.map Subtype.val id i)) :=
    hb.linearIndependent.comp φ hφ
  have hrange : Set.range (fun i : R₀ ⊕ Fin κ => F (Sum.map Subtype.val id i)) = F '' b := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, (φ i).2, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      rcases j with b₀ | i
      · exact ⟨Sum.inl ⟨b₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩, rfl⟩
      · exact ⟨Sum.inr i, rfl⟩
  have hspan' : ∀ j, F j ∈ Submodule.span K
      (Set.range fun i : R₀ ⊕ Fin κ => F (Sum.map Subtype.val id i)) := fun j => by
    rw [hrange]
    exact hspan ⟨j, Set.mem_univ _, rfl⟩
  refine ⟨R₀, ?_, hli, hspan'⟩
  have h1 := finrank_span_eq_card hli
  have h2 : Submodule.span K (Set.range fun i : R₀ ⊕ Fin κ => F (Sum.map Subtype.val id i)) =
      Submodule.span K (Set.range F.row) := by
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      exact ⟨_, rfl⟩
    · rintro _ ⟨j, rfl⟩
      exact hspan' j
  rw [Matrix.rank_eq_finrank_span_row, ← h2, h1]
  simp

/-- Pivot columns containing an independent set. Let `St` be a matrix with linearly independent
rows, indexed by a finite type `ι`, and let `Pre` be a set of columns such that every vector
supported on `Pre` in the kernel of `St` is zero. Then there are `|ι|` columns, containing
`Pre`, on which `St` restricts to an invertible matrix. -/
theorem exists_pivot_columns {ι : Type*} [Fintype ι] [DecidableEq ι] {u : ℕ}
    (St : Matrix ι (Fin u) K) (hrows : LinearIndependent K St.row) (Pre : Finset (Fin u))
    (hPre : ∀ lam : Fin u → K, (∀ c ∉ Pre, lam c = 0) → St *ᵥ lam = 0 → lam = 0) :
    ∃ e : ι → Fin u, Pre ⊆ Finset.univ.image e ∧ (St.submatrix id e).det ≠ 0 := by
  classical
  have hwPre : LinearIndepOn K St.col (Pre : Set (Fin u)) := by
    rw [linearIndepOn_iff]
    intro l hl h0
    have hsupp : ∀ c ∉ Pre, l c = 0 := fun c hc =>
      Finsupp.notMem_support_iff.mp fun h => hc ((Finsupp.mem_supported K l).mp hl h)
    have hlam : St *ᵥ ⇑l = 0 := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)] at h0
      funext i
      have := congrFun h0 i
      simpa [Matrix.mulVec, dotProduct, mul_comm] using this
    exact DFunLike.coe_injective (hPre l hsupp hlam)
  obtain ⟨b, -, hPb, hspan, hb⟩ := exists_linearIndepOn_extension hwPre (Set.subset_univ _)
  -- `b` has `|ι|` elements
  have hcols : finrank K (Submodule.span K (Set.range St.col)) = Fintype.card ι := by
    rw [← Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_row,
      finrank_span_eq_card hrows]
  have hbspan : Submodule.span K (St.col '' b) = Submodule.span K (Set.range St.col) := by
    refine le_antisymm (Submodule.span_mono (Set.image_subset_range _ _)) ?_
    rw [Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    exact hspan ⟨c, Set.mem_univ _, rfl⟩
  have hbcard : Fintype.card b = Fintype.card ι := by
    have h1 := finrank_span_eq_card hb.linearIndependent
    rw [← Set.image_eq_range, hbspan, hcols] at h1
    exact h1.symm
  let eqv : ι ≃ b := Fintype.equivOfCardEq hbcard.symm
  refine ⟨fun i => (eqv i : Fin u), fun c hc => ?_, ?_⟩
  · have hcb : c ∈ b := hPb hc
    exact Finset.mem_image.mpr ⟨eqv.symm ⟨c, hcb⟩, Finset.mem_univ _, by simp⟩
  · have hli : LinearIndependent K (St.submatrix id fun i => (eqv i : Fin u)).col := by
      have := hb.linearIndependent.comp eqv eqv.injective
      convert this using 1
      ext j i
      rfl
    have hunit := Matrix.linearIndependent_col_iff_isUnit.mp hli
    exact (Matrix.isUnit_iff_isUnit_det _).mp hunit |>.ne_zero

end Pivots

/-! ## The graph agreement lemma -/

section Agreement

universe u

variable {k : Type*} {K : Type u} [Field k] [Field K] [Algebra k K] [DecidableEq K]

open AgreementCheck in
/-- The graph agreement lemma. Let `k ⊆ K` be fields and let `ζ_b ∈ k` (`b < t`) be distinct
matching nodes in `K` for degree less than `p ≤ t` and at most `u` polynomials. Let `M` be a
`t × u` matrix over `K` whose entries are algebraically independent over `k`. Let `U` be a
`κ × u` matrix over `K`, with `n - 1 ≤ κ ≤ u`, in which every `κ` columns are linearly
independent and whose entries generate a field of transcendence degree at most `θ` over `k`.
Let `r_c ∈ K^p` and `l ∈ K^t` be arbitrary, and let `E_bc = M_bc (V_b r_c - l_b)` be the leakage
matrix. Let `ρ` be the rank of `E` modulo the row space of `U`. If the width check holds for
`(t, u, p, n, κ, θ, ρ)`, with `2 ≤ n ≤ u`, then some `n` columns have the same right vector. -/
theorem graph_agreement {t u p n κ θ : ℕ} (ζ : Fin t → k)
    (hζ : MatchingNodes (fun b => algebraMap k K (ζ b)) p u)
    (hζinj : Function.Injective fun b => algebraMap k K (ζ b)) (hpt : p ≤ t)
    (hn : 2 ≤ n) (hnu : n ≤ u) (hκn : n - 1 ≤ κ) (hκu : κ ≤ u)
    (M : Matrix (Fin t) (Fin u) K)
    (hM : AlgebraicIndependent k (fun q : Fin t × Fin u => M q.1 q.2))
    (U : Matrix (Fin κ) (Fin u) K)
    (hU : ∀ e : Fin κ → Fin u, Function.Injective e → (U.submatrix id e).det ≠ 0)
    (hθ : Algebra.trdeg k (IntermediateField.adjoin k
      (Set.range fun q : Fin κ × Fin u => U q.1 q.2)) ≤ θ)
    (r : Fin u → Fin p → K) (l : Fin t → K)
    (hcheck : Check t u p n κ θ
      ((Matrix.fromRows (leakage (fun b => algebraMap k K (ζ b)) M r l) U).rank - κ)) :
    ∃ c, n ≤ (Finset.univ.filter fun c' => r c' = r c).card := by
  by_contra hcon
  push Not at hcon
  have hgroups : ∀ c, (Finset.univ.filter fun c' => r c' = r c).card ≤ n - 1 := fun c => by
    have := hcon c
    omega
  set ζK : Fin t → K := fun b => algebraMap k K (ζ b)
  set E := leakage ζK M r l
  set Fm := Matrix.fromRows E U
  set ρ := Fm.rank - κ
  obtain ⟨hC, hB, hBC, w₁, hκw₁, hw₁W, -, -⟩ := id hcheck
  -- the rows of `U` are linearly independent
  have hUrows : LinearIndependent K fun i : Fin κ => Fm (Sum.inr i) := by
    have h1 := Matrix.linearIndependent_rows_of_det_ne_zero
      (hU (Fin.castLE hκu) (Fin.castLE_injective hκu))
    refine LinearIndependent.of_comp (LinearMap.funLeft K K (Fin.castLE hκu)) ?_
    convert h1 using 1
    funext i
    ext j
    rfl
  have hUrank : κ ≤ Fm.rank := by
    rw [Matrix.rank_eq_finrank_span_row]
    have h1 := finrank_span_eq_card hUrows
    rw [Fintype.card_fin] at h1
    have h2 : Submodule.span K (Set.range fun i => Fm (Sum.inr i)) ≤
        Submodule.span K (Set.range Fm.row) := Submodule.span_mono (by
      rintro _ ⟨i, rfl⟩
      exact ⟨Sum.inr i, rfl⟩)
    have h3 := Submodule.finrank_mono h2
    omega
  obtain ⟨R₀, hR₀card, hR₀li, hR₀span⟩ := exists_stack_rows Fm hUrows
  have hρ : R₀.card = ρ := by omega
  have hs₀u : ρ + κ ≤ u := by
    have := Matrix.rank_le_card_width Fm
    rw [Fintype.card_fin] at this
    omega
  -- not all right vectors are equal
  have hr : ∃ c c', r c ≠ r c' := by
    by_contra hall
    push Not at hall
    have h0 : 0 < u := by omega
    have := hgroups ⟨0, h0⟩
    rw [Finset.filter_true_of_mem fun c _ => hall c _, Finset.card_univ, Fintype.card_fin] at this
    omega
  -- outside rows, matches and mismatches
  set Out : Finset (Fin t) := R₀ᶜ
  have hOut : Out.card = A t ρ := by
    change R₀ᶜ.card = t - ρ
    rw [Finset.card_compl, Fintype.card_fin, hρ]
  set mism : Fin u → ℕ := fun c => (Out.filter fun b => evalVec ζK b (r c) ≠ l b).card
  set mtch : Fin u → ℕ := fun c => (Out.filter fun b => evalVec ζK b (r c) = l b).card
  have hmm : ∀ c, mtch c + mism c = A t ρ := fun c => by
    rw [← hOut]
    exact Finset.card_filter_add_card_filter_not _
  -- columns sorted by mismatches
  set σ := Tuple.sort mism
  have hsorted : ∀ c c', ((σ.symm c : Fin u) : ℕ) ≤ (σ.symm c' : Fin u) → mism c ≤ mism c' := by
    intro c c' h
    have := Tuple.monotone_sort mism (show σ.symm c ≤ σ.symm c' from h)
    simpa [σ] using this
  set pre : ℕ → Finset (Fin u) := fun j =>
    (Finset.univ.filter fun i : Fin u => (i : ℕ) < j).image σ
  have hpre_mem : ∀ j c, c ∈ pre j ↔ ((σ.symm c : Fin u) : ℕ) < j := by
    intro j c
    simp only [pre, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      simpa using hi
    · intro h
      exact ⟨σ.symm c, h, by simp⟩
  have hpre_card : ∀ j ≤ u, (pre j).card = j := by
    intro j hj
    rw [Finset.card_image_of_injective _ σ.injective, Fin.card_filter_val_lt]
    omega
  -- the longest prefix accepted by the test
  set passes : ℕ → Prop := fun j => ∀ c ∈ pre j, prefixThreshold p n κ θ j ≤ (mtch c : ℤ)
  set S := (Finset.Icc κ (W t κ ρ)).filter fun j => j = κ ∨ passes j
  have hκS : κ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hκw₁.trans hw₁W⟩,
    Or.inl rfl⟩
  set w := S.max' ⟨κ, hκS⟩
  have hwS : w ∈ S := Finset.max'_mem _ _
  have hκw : κ ≤ w := Finset.le_max' S κ hκS
  have hwW : w ≤ W t κ ρ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hwS).1).2
  have hWs₀ : W t κ ρ ≤ ρ + κ := min_le_right _ _
  set Pre := pre w
  have hPrecard : Pre.card = w := hpre_card w (by omega)
  -- the prefix columns are independent in the rows of `E` and `U`
  have hPreind : ∀ lam : Fin u → K, (∀ c ∉ Pre, lam c = 0) → Fm *ᵥ lam = 0 → lam = 0 := by
    intro lam hsupp h0
    rw [Matrix.fromRows_mulVec] at h0
    have hE0 : E *ᵥ lam = 0 := funext fun b => by simpa using congrFun h0 (Sum.inl b)
    have hU0 : U *ᵥ lam = 0 := funext fun i => by simpa using congrFun h0 (Sum.inr i)
    rcases (Finset.mem_filter.mp hwS).2 with hwκ | hpass
    · by_contra hlam
      have h1 := lt_card_support_of_mulVec_eq_zero U hκu hU lam hlam hU0
      have hsub : (Finset.univ.filter fun c => lam c ≠ 0) ⊆ Pre := fun c hc => by
        by_contra h
        exact (Finset.mem_filter.mp hc).2 (hsupp c h)
      have h2 := Finset.card_le_card hsub
      omega
    · refine prefix_independent ζ hζ M hM U hκu hU hθ r l Out hκn hgroups Pre
        (fun c hc => ?_) lam hsupp hE0 hU0
      rw [hPrecard]
      exact hpass c hc
  -- pivot columns containing the prefix
  set St : Matrix (R₀ ⊕ Fin κ) (Fin u) K := Fm.submatrix (Sum.map Subtype.val id) id
  have hStPre : ∀ lam : Fin u → K, (∀ c ∉ Pre, lam c = 0) → St *ᵥ lam = 0 → lam = 0 := by
    intro lam hsupp h0
    refine hPreind lam hsupp ?_
    let φ : (Fin u → K) →ₗ[K] K :=
      { toFun := fun x => x ⬝ᵥ lam
        map_add' := fun x y => add_dotProduct x y lam
        map_smul' := fun a x => smul_dotProduct a x lam }
    have hle : Submodule.span K
        (Set.range fun i : R₀ ⊕ Fin κ => Fm (Sum.map Subtype.val id i)) ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact congrFun h0 i
    funext j
    exact hle (hR₀span j)
  obtain ⟨e, hPree, hdet⟩ := exists_pivot_columns St hR₀li Pre hStPre
  have he : Function.Injective e := by
    intro a b hab
    by_contra hne
    exact hdet (Matrix.det_zero_of_column_eq hne (by intro c; simp [hab]))
  set Piv := Finset.univ.image e
  set Unsel := Pivᶜ
  have hUnselcard : Unsel.card = B u κ ρ := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_image_of_injective _ he]
    simp [B, hρ]
  have hpA : p ≤ t - R₀.card := by
    have : 0 < C t p ρ := hC
    unfold C at this
    omega
  have hrc := reconstruction_count ζ hζ hζinj hpt M hM U hθ r l hr R₀ e hdet
    (by rw [hR₀card]) hpA
  have hA' : t - R₀.card = A t ρ := by rw [hρ]; rfl
  have hC' : t - R₀.card - p = C t p ρ := by rw [hρ]; rfl
  have hN' : t + p * (R₀.card + κ - 1) - 1 + θ = N t p κ θ ρ := by rw [hρ]; rfl
  by_cases hall : ∀ c ∈ Unsel, C t p ρ ≤ mism c
  · -- every unselected column has at least `C` mismatches
    have h := hrc ∅ (Finset.empty_subset _) 0 (by simp)
    simp only [Finset.image_empty, Finset.card_empty, zero_mul, add_zero, Nat.sub_self,
      mul_zero] at h
    rw [hC', hN'] at h
    have hsum : ∑ c ∈ Unsel, min (mism c) (C t p ρ) = B u κ ρ * C t p ρ := by
      rw [Finset.sum_congr rfl fun c hc => min_eq_right (hall c hc), Finset.sum_const,
        hUnselcard, smul_eq_mul]
    change ∑ c ∈ Unsel, min (mism c) (C t p ρ) ≤ N t p κ θ ρ at h
    omega
  · push Not at hall
    obtain ⟨c₁, hc₁U, hc₁lt⟩ := hall
    obtain ⟨cs, hcsU, hcsmin⟩ := Finset.exists_min_image Unsel mism ⟨c₁, hc₁U⟩
    set d := mism cs
    have hdC : d < C t p ρ := (hcsmin c₁ hc₁U).trans_lt hc₁lt
    have hcsPre : cs ∉ Pre := fun h => (Finset.mem_compl.mp hcsU) (hPree h)
    have hposcs : w ≤ ((σ.symm cs : Fin u) : ℕ) := by
      by_contra h
      exact hcsPre ((hpre_mem w cs).mpr (by omega))
    have hPred : ∀ c ∈ Pre, mism c ≤ d := fun c hc =>
      hsorted c cs (by have := (hpre_mem w c).mp hc; omega)
    have h := hrc Pre hPree d hPred
    rw [hC', hA', hN'] at h
    change ∑ c ∈ Unsel, min (mism c) (C t p ρ) + (Pre.image r).card * (A t ρ - d) +
      p * (Pre.card - (Pre.image r).card) ≤ N t p κ θ ρ at h
    have hBd : B u κ ρ * d ≤ ∑ c ∈ Unsel, min (mism c) (C t p ρ) := by
      rw [← hUnselcard, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun c hc => le_min (hcsmin c hc) hdC.le
    -- the number of groups in the prefix
    set g := (Pre.image r).card
    have hfib : ∀ T : Finset (Fin u), T.card ≤ (T.image r).card * (n - 1) := by
      intro T
      have hsub : T ⊆ (T.image r).biUnion fun v => Finset.univ.filter fun c' => r c' = v := by
        intro c hc
        exact Finset.mem_biUnion.mpr ⟨r c, Finset.mem_image_of_mem r hc, by simp⟩
      refine (Finset.card_le_card hsub).trans
        (Finset.card_biUnion_le_card_mul _ _ _ fun v hv => ?_)
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hv
      exact hgroups c
    have hg₀ : g₀ n w ≤ g := g₀_le hn (hPrecard ▸ hfib Pre)
    have hgw : g ≤ w := Finset.card_image_le.trans hPrecard.le
    -- the overlap bound on the outside rows
    have hd₀ : d₀ t p n ρ w ≤ d := by
      set G1 := (insert cs Pre).image r
      have hw1 : w + 1 ≤ G1.card * (n - 1) := by
        have := hfib (insert cs Pre)
        rwa [Finset.card_insert_of_notMem hcsPre, hPrecard] at this
      have hg1 := g₁_le hn hw1
      obtain ⟨G', hG'G1, hG'card⟩ := Finset.exists_subset_card_eq hg1
      have h2g := two_le_g₁ hn (hκn.trans hκw)
      have hG'u : Fintype.card G' ≤ u := by
        rw [Fintype.card_coe]
        refine (Finset.card_le_card hG'G1).trans (Finset.card_image_le.trans ?_)
        simpa using Finset.card_le_univ (insert cs Pre)
      set Ev : (Fin p → K) → Finset (Fin t) := fun v => Out.filter fun b => evalVec ζK b v = l b
      have hov := (hζ G' hG'u (fun v => (v : Fin p → K)) Subtype.val_injective l
        (fun v => Ev v) (fun v b hb => (Finset.mem_filter.mp hb).2)).1
        (by rw [Fintype.card_coe, hG'card]; exact h2g)
      rw [Fintype.card_coe, hG'card] at hov
      have hU1 : (Finset.univ.biUnion fun v : G' => Ev v).card ≤ A t ρ := by
        rw [← hOut]
        exact Finset.card_le_card (Finset.biUnion_subset.mpr fun v _ => Finset.filter_subset _ _)
      have hS1 : g₁ n w * (A t ρ - d) ≤ ∑ v : G', (Ev v).card := by
        rw [← hG'card, ← Fintype.card_coe, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
        refine Finset.sum_le_sum fun v _ => ?_
        obtain ⟨c, hc, hcv⟩ := Finset.mem_image.mp (hG'G1 v.2)
        have hcd : mism c ≤ d := by
          rcases Finset.mem_insert.mp hc with rfl | hc
          · exact le_rfl
          · exact hPred c hc
        have := hmm c
        change A t ρ - d ≤ (Out.filter fun b => evalVec ζK b (v : Fin p → K) = l b).card
        rw [← hcv]
        change A t ρ - d ≤ mtch c
        omega
      refine d₀_le_of_overlap le_rfl (by omega) hdC.le (by unfold C at hC; unfold A; omega) ?_
      omega
    -- the failure of the next prefix
    have hd₁ : d₁ t p n κ θ ρ w ≤ d := by
      unfold d₁
      split_ifs with hwW'
      · have hT : (A t ρ : ℤ) - prefixThreshold p n κ θ (w + 1) + 1 ≤ d := by
          have hnot : ¬ passes (w + 1) := by
            intro hp
            have hmem : w + 1 ∈ S := Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Or.inr hp⟩
            have := Finset.le_max' S (w + 1) hmem
            omega
          simp only [passes, not_forall, not_le] at hnot
          obtain ⟨c, hc, hlt⟩ := hnot
          have hposc := (hpre_mem (w + 1) c).mp hc
          have h1 := hsorted c cs (by omega)
          have h2 := hmm c
          have h3 : (mtch c : ℤ) + mism c = A t ρ := by exact_mod_cast h2
          have h4 : (mism c : ℤ) ≤ d := by exact_mod_cast h1
          linarith
        exact (min_le_right _ _).trans (max_le (by exact_mod_cast hd₀) hT)
      · exact_mod_cast hd₀
    -- the comparison
    have hcost := cost_le (u := u) hg₀ hgw hd₁ hdC.le (by unfold C at hC; unfold A; omega)
    have hgt := Check.cost_gt hn hcheck hκw
    have hfin : B u κ ρ * d + g * (A t ρ - d) + p * (w - g) ≤ N t p κ θ ρ := by
      rw [← hPrecard]
      omega
    have : (N t p κ θ ρ : ℤ) < (N t p κ θ ρ : ℤ) :=
      hgt.trans_le (hcost.trans (by exact_mod_cast hfin))
    exact lt_irrefl _ this

end Agreement

end OpenTanuki.Coding
