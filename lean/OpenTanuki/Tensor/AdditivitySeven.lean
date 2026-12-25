import OpenTanuki.Tensor.AdditivitySix

/-! Additivity of the tensor rank for a summand of rank seven. Write `T ⊕ T'` for the direct sum of
two tensors, `R` for the tensor rank, and `ρ₁`, `ρ₂`, `ρ₃` for the ranks of the three flattenings of
`T'`. Additivity `R(T ⊕ T') = R(T) + R(T')` is known when `R(T') ≤ ρᵢ + 2` for one mode `i`. This
module proves it when `R(T') ≤ ρᵢ + 3` for one mode, and whenever one of the two summands has rank
at most seven, over every field.

The new step concerns a single projection. Fix a decomposition of `T ⊕ T'` of length `r`, and let
`E` be the span of the second-block parts of the first factors over the terms whose second factor
meets the first block. The proof of the projection inequality of Buczyński, Postinghel and
Rupniewski (their Lemma 3.5) gives `R(T) + dim E + dim W ≤ r` for the space `W` spanned by the
third-mode slices of `T'` and by the products of first and second factors of the terms whose second
factor misses the first block. When `dim E ≤ 1`, every other term contributes to the corner of the
second blocks a matrix `x ⊗ y` for one fixed vector `x`. So the restriction of `W` to that corner is
spanned by matrices of rank at most one and contains every slice of `T'`, which gives
`R(T') ≤ dim W` and `R(T) + dim E + R(T') ≤ r`. This replaces the hook theorem, which needs two
projections of dimension at most one, and it follows the deletion-free argument of a December 2026
preprint of Pullagurla, Zenodo 10.5281/zenodo.25571820 (Lemma 11 there).

Now suppose that `R(T') ≤ ρ₃ + 3` and `r < R(T) + R(T')`. The two inequalities force `dim E = 2`
and make `W` equal to the span of the slices of `T'`. So every term whose second factor misses the
first block has its second-block product in the span of the slices. Exchanging the first two modes
gives the same for every term whose first factor misses the first block, and it bounds by two the
dimension of the span `G` of the second-block parts of the second factors over the terms whose first
factor meets the first block. For each remaining term the second-block parts of the first and
second factors lie in `E` and `G`, so its second-block product lies in the span of four matrices of
rank one, and every matrix in that span has rank at most two. A dimension count inside the span of
the slices, of dimension `ρ₃`, then gives `R(T') ≤ ρ₃ + 2`, and the one-mode theorem for `ρ₃ + 2`
contradicts `r < R(T) + R(T')`.

A summand of rank seven either has a flattening of rank at least four, and then satisfies
`R(T') ≤ ρᵢ + 3`, or has all three flattenings of rank at most three. In the second case
`R(T') ≤ 6`, by the theorem of Lavrauw, Pavan and Zanella that every tensor of format `3 × 3 × 3`
has rank at most six over every field. The proof here, after Pullagurla, clears a border of the
slices. Suppose first that some nonzero combination `S` of the slices is singular, with `h S = 0`
and `S k = 0` for nonzero vectors `h` and `k`. Then three matrices of rank one bring the other two
slices into the space of matrices annihilated by `h` on the left and by `k` on the right. Three
matrices of that space form a tensor whose second and third flattenings have rank at most two, so
it compresses to format `3 × 2 × 2` and has rank at most three. If instead every nonzero combination
is invertible, the first slice becomes the identity, every nonzero vector `v` lies outside the span
of `B v` and `C v` for the other two slices `B` and `C`, and the same clearing works with a
functional that is one at `v` and vanishes at `B v` and `C v`. Either way the rank is at most
`3 + 3`.

The proofs use neither digestion lemma (Lemma 4.15 of Buczyński, Postinghel and Rupniewski, and
Lemma 6.3.3 of Rupniewski). They cover the case of two summands of rank seven, which Rupniewski
proves over the complex numbers. -/

namespace OpenTanuki

open Finset Matrix

variable {m n k m' n' k' : ℕ}

section Field

variable {F : Type*} [Field F]

/-! Ranks from spanning sets of matrices of rank one. -/

private theorem exists_eq_smul_of_finrank_le_one₇ {S : Submodule F (Vec m F)}
    (h : Module.finrank F S ≤ 1) : ∃ x : Vec m F, ∀ w ∈ S, ∃ c : F, w = c • x := by
  obtain ⟨v, hv⟩ := finrank_le_one_iff.mp h
  refine ⟨v, fun w hw => ?_⟩
  obtain ⟨c, hc⟩ := hv ⟨w, hw⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simpa using this.symm

/-- Let `T'` be a tensor whose third-mode slices all lie in a space `Z` of matrices, flattened to
vectors indexed by pairs of indices. If `Z` is spanned by its matrices of rank at most one, then
the rank of `T'` is at most the dimension of `Z`. -/
theorem tensorRank_le_finrank_of_flatThird_mem {T' : Tensor m' n' k' F}
    (Z : Submodule F (Fin m' × Fin n' → F))
    (hspan : Z ≤ Submodule.span F {y | y ∈ Z ∧ ∃ (u : Vec m' F) (w : Vec n' F),
      ∀ i j, y (i, j) = u i * w j})
    (hrow : ∀ o, (fun p : Fin m' × Fin n' => T' p.1 p.2 o) ∈ Z) :
    tensorRank T' ≤ Module.finrank F Z := by
  classical
  set Ω : Set (Fin m' × Fin n' → F) := {y | y ∈ Z ∧ ∃ (u : Vec m' F) (w : Vec n' F),
      ∀ i j, y (i, j) = u i * w j} with hΩ
  obtain ⟨b, hbΩ, hbspan, hbli⟩ := exists_linearIndependent F Ω
  have : Finite b := hbli.finite_of_isNoetherian
  let _ := Fintype.ofFinite b
  have hrange : Set.range (fun t : b => (t : Fin m' × Fin n' → F)) = b :=
    Subtype.range_coe_subtype
  have hΩZ : Submodule.span F Ω ≤ Z := Submodule.span_le.mpr fun y hy => hy.1
  have hcard : Fintype.card b ≤ Module.finrank F Z := by
    have h₁ := linearIndependent_iff_card_eq_finrank_span.mp hbli
    rw [hrange, Set.finrank, hbspan] at h₁
    exact h₁.trans_le (Submodule.finrank_mono hΩZ)
  have hle := tensorRank_le_of_flatFirst_mem_span (T' := T'.cycle.cycle)
    (fun t : b => (t : Fin m' × Fin n' → F)) (fun t => (hbΩ t.2).2) fun o => by
      rw [hrange, hbspan]
      exact hspan (hrow o)
  rw [tensorRank_cycle, tensorRank_cycle] at hle
  omega

/-- Let `T'` be a tensor and `Γ` a set of matrices of rank at most one, flattened to vectors
indexed by pairs of indices. If every third-mode slice of `T'` lies in the span of `Γ`, then the
rank of `T'` is at most the dimension of that span. -/
theorem tensorRank_le_finrank_span_of_flatThird_mem {T' : Tensor m' n' k' F}
    (Γ : Set (Fin m' × Fin n' → F))
    (hΓ : ∀ y ∈ Γ, ∃ (u : Vec m' F) (w : Vec n' F), ∀ i j, y (i, j) = u i * w j)
    (hrow : ∀ o, (fun p : Fin m' × Fin n' => T' p.1 p.2 o) ∈ Submodule.span F Γ) :
    tensorRank T' ≤ Module.finrank F (Submodule.span F Γ) :=
  tensorRank_le_finrank_of_flatThird_mem _
    (Submodule.span_mono fun y hy => ⟨Submodule.subset_span hy, hΓ y hy⟩) hrow

private theorem finrank_span_union_le (A B : Set (Fin m' × Fin n' → F)) :
    Module.finrank F (Submodule.span F (A ∪ B)) ≤
      Module.finrank F (Submodule.span F A) + Module.finrank F (Submodule.span F B) := by
  rw [Submodule.span_union]
  have := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span F A) (Submodule.span F B)
  omega

private theorem finrank_span_range_le {ι : Type*} [Fintype ι] (f : ι → (Fin m' × Fin n' → F)) :
    Module.finrank F (Submodule.span F (Set.range f)) ≤ Fintype.card ι := by
  simpa [Set.finrank] using finrank_range_le_card (R := F) f

/-! The projection inequality for the slices and the terms that miss the first block. -/

/-- The projection inequality with the slices of `T'` and the terms whose second factor misses the
first block. Let `D` be a decomposition of length `r` of `T ⊕ T'` with terms `a t ⊗ b t ⊗ c t`, and
let `E` be the span of the second-block parts of the vectors `a t` over the terms whose vector `b t`
has a nonzero first-block part. Let `W` be the span of the third-mode slices of `T ⊕ T'` at the
second-block indices of the third mode, which are the slices of `T'` placed in the corner of the
second blocks, together with the matrices `a t ⊗ b t` of the terms whose vector `b t` vanishes on
the first block. Then `R(T) + dim E + dim W ≤ r`. -/
theorem tensorRank_add_finrank_add_finrank_slices_le (T : Tensor m n k F) (T' : Tensor m' n' k' F)
    {r : ℕ} (D : Decomposition (T.directSum T') r) :
    tensorRank T + Module.finrank F (Submodule.span F ((fun t i => D.a t (Fin.natAdd m i)) ''
        {t | (fun j => D.b t (Fin.castAdd n' j)) ≠ 0})) +
      Module.finrank F ↥(Submodule.span F (Set.range fun o (p : Fin (m + m') × Fin (n + n')) =>
          T.directSum T' p.1 p.2 (Fin.natAdd k o)) ⊔
        Submodule.span F ((fun t (p : Fin (m + m') × Fin (n + n')) => D.a t p.1 * D.b t p.2) ''
          {t | (fun j => D.b t (Fin.castAdd n' j)) = 0})) ≤ r := by
  classical
  let v : Fin r → (Fin (m + m') × Fin (n + n') → F) := fun t p => D.a t p.1 * D.b t p.2
  let sl : Fin k' → (Fin (m + m') × Fin (n + n') → F) :=
    fun o p => T.directSum T' p.1 p.2 (Fin.natAdd k o)
  set Zt := {t : Fin r | (fun j => D.b t (Fin.castAdd n' j)) = 0} with hZt
  set W := Submodule.span F (Set.range sl) ⊔ Submodule.span F (v '' Zt) with hW
  have hslv : ∀ o, sl o = ∑ t, D.c t (Fin.natAdd k o) • v t := by
    intro o
    funext p
    simp only [sl, v, D.coefficients, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun t _ => by ring
  have hWV : W ≤ Submodule.span F (Set.range v) := by
    apply sup_le
    · rw [Submodule.span_le]
      rintro _ ⟨o, rfl⟩
      rw [hslv o]
      exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
    · exact Submodule.span_mono (Set.image_subset_range _ _)
  have hWker : ∀ y ∈ W, ∀ i j, y (i, Fin.castAdd n' j) = 0 := by
    intro y hy
    refine Submodule.span_induction
      (p := fun (y : Fin (m + m') × Fin (n + n') → F) _ => ∀ i j, y (i, Fin.castAdd n' j) = 0)
      ?_ ?_ ?_ ?_ (by rwa [hW, ← Submodule.span_union] at hy)
    · rintro z (⟨o, rfl⟩ | ⟨t, ht, rfl⟩) i j
      · induction i using Fin.addCases <;> simp [sl, Tensor.directSum]
      · have := congrFun ht j
        simp only [Pi.zero_apply] at this
        simp [v, this]
    · intro i j
      rfl
    · intro y z _ _ hy hz i j
      simp [hy i j, hz i j]
    · intro c y _ hy i j
      simp [hy i j]
  exact tensorRank_add_finrank_add_finrank_le_of_le_ker T T' D W hWV hWker

/-! Additivity when the projected space has dimension at most one. -/

/-- Additivity from one projection of dimension at most one. Let `D` be a decomposition of length
`r` of `T ⊕ T'` with terms `a t ⊗ b t ⊗ c t`, and let `E` be the span of the second-block parts of
the vectors `a t` over the terms whose vector `b t` has a nonzero first-block part. If `E` has
dimension at most one, then `R(T) + dim E + R(T') ≤ r`. In particular, every decomposition of length
`r < R(T) + R(T')` has `dim E ≥ 2`. -/
theorem tensorRank_add_finrank_add_tensorRank_le_of_finrank_le_one (T : Tensor m n k F)
    (T' : Tensor m' n' k' F) {r : ℕ} (D : Decomposition (T.directSum T') r)
    (hE : Module.finrank F (Submodule.span F ((fun t i => D.a t (Fin.natAdd m i)) ''
        {t | (fun j => D.b t (Fin.castAdd n' j)) ≠ 0})) ≤ 1) :
    tensorRank T + Module.finrank F (Submodule.span F ((fun t i => D.a t (Fin.natAdd m i)) ''
        {t | (fun j => D.b t (Fin.castAdd n' j)) ≠ 0})) + tensorRank T' ≤ r := by
  classical
  obtain ⟨x, hx⟩ := exists_eq_smul_of_finrank_le_one₇ hE
  let v : Fin r → (Fin (m + m') × Fin (n + n') → F) := fun t p => D.a t p.1 * D.b t p.2
  let sl : Fin k' → (Fin (m + m') × Fin (n + n') → F) :=
    fun o p => T.directSum T' p.1 p.2 (Fin.natAdd k o)
  set Zt := {t : Fin r | (fun j => D.b t (Fin.castAdd n' j)) = 0} with hZt
  set W := Submodule.span F (Set.range sl) ⊔ Submodule.span F (v '' Zt) with hW
  have hkey : tensorRank T + Module.finrank F (Submodule.span F
      ((fun t i => D.a t (Fin.natAdd m i)) '' {t | (fun j => D.b t (Fin.castAdd n' j)) ≠ 0})) +
      Module.finrank F W ≤ r := tensorRank_add_finrank_add_finrank_slices_le T T' D
  have hslv : ∀ o, sl o = ∑ t, D.c t (Fin.natAdd k o) • v t := by
    intro o
    funext p
    simp only [sl, v, D.coefficients, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun t _ => by ring
  -- the restriction to the corner of the second blocks
  let ρ : (Fin (m + m') × Fin (n + n') → F) →ₗ[F] (Fin m' × Fin n' → F) :=
    LinearMap.funLeft F F (fun q : Fin m' × Fin n' => (Fin.natAdd m q.1, Fin.natAdd n q.2))
  have hρv : ∀ t, ρ (v t) = fun q => D.a t (Fin.natAdd m q.1) * D.b t (Fin.natAdd n q.2) := by
    intro t
    rfl
  have hs : ∀ t, ∃ c : F, t ∉ Zt → (fun i => D.a t (Fin.natAdd m i)) = c • x := by
    intro t
    by_cases ht : t ∈ Zt
    · exact ⟨0, fun h => absurd ht h⟩
    · obtain ⟨c, hc⟩ := hx _ (Submodule.subset_span ⟨t, ht, rfl⟩)
      exact ⟨c, fun _ => hc⟩
  choose s hs using hs
  -- the restricted space is spanned by matrices of rank at most one
  have hspan : W.map ρ ≤ Submodule.span F {y | y ∈ W.map ρ ∧ ∃ (u : Vec m' F) (w : Vec n' F),
      ∀ i j, y (i, j) = u i * w j} := by
    have hWspan : W.map ρ = Submodule.span F (ρ '' (Set.range sl ∪ v '' Zt)) := by
      rw [hW, ← Submodule.span_union, Submodule.map_span]
    conv_lhs => rw [hWspan]
    rw [Submodule.span_le]
    have hvΩ : ∀ t ∈ Zt, ρ (v t) ∈ {y | y ∈ W.map ρ ∧ ∃ (u : Vec m' F) (w : Vec n' F),
        ∀ i j, y (i, j) = u i * w j} := fun t ht =>
      ⟨Submodule.mem_map_of_mem (Submodule.mem_sup_right (Submodule.subset_span ⟨t, ht, rfl⟩)),
        fun i => D.a t (Fin.natAdd m i), fun j => D.b t (Fin.natAdd n j), fun i j => rfl⟩
    rintro _ ⟨y, (⟨o, rfl⟩ | ⟨t, ht, rfl⟩), rfl⟩
    · set s₁ := ∑ t ∈ univ.filter (· ∈ Zt), D.c t (Fin.natAdd k o) • v t with hs₁
      set s₂ := ∑ t ∈ univ.filter (· ∉ Zt), D.c t (Fin.natAdd k o) • v t with hs₂
      have hsplit : sl o = s₁ + s₂ := by
        rw [hslv o, hs₁, hs₂, Finset.sum_filter_add_sum_filter_not]
      have hs₁W : s₁ ∈ W := Submodule.sum_mem _ fun t ht => Submodule.smul_mem _ _
        (Submodule.mem_sup_right (Submodule.subset_span ⟨t, (Finset.mem_filter.mp ht).2, rfl⟩))
      have hslW : sl o ∈ W := Submodule.mem_sup_left (Submodule.subset_span ⟨o, rfl⟩)
      rw [hsplit, map_add]
      refine Submodule.add_mem _ ?_ (Submodule.subset_span ⟨?_, x, fun j =>
        ∑ t ∈ univ.filter (· ∉ Zt), D.c t (Fin.natAdd k o) * s t * D.b t (Fin.natAdd n j), ?_⟩)
      · rw [hs₁, map_sum]
        exact Submodule.sum_mem _ fun t ht => by
          rw [map_smul]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (hvΩ t (Finset.mem_filter.mp ht).2))
      · have e : s₂ = sl o - s₁ := by rw [hsplit]; abel
        rw [e]
        exact Submodule.mem_map_of_mem (W.sub_mem hslW hs₁W)
      · intro i j
        rw [hs₂, map_sum, Finset.sum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have e := congrFun (hs t (Finset.mem_filter.mp ht).2) i
        simp only [Pi.smul_apply, smul_eq_mul] at e
        rw [map_smul, Pi.smul_apply, hρv, smul_eq_mul]
        simp only
        rw [e]
        ring
    · exact Submodule.subset_span (hvΩ t ht)
  have hrow : ∀ o, (fun p : Fin m' × Fin n' => T' p.1 p.2 o) ∈ W.map ρ := by
    intro o
    have e : (fun p : Fin m' × Fin n' => T' p.1 p.2 o) = ρ (sl o) := by
      funext p
      simp [ρ, sl, LinearMap.funLeft_apply]
    rw [e]
    exact Submodule.mem_map_of_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨o, rfl⟩))
  have hR := tensorRank_le_finrank_of_flatThird_mem (T' := T') (W.map ρ) hspan hrow
  have hmap := Submodule.finrank_map_le ρ W
  omega

/-! The flattening bound plus three in one mode. -/

/-- The structure of a short decomposition. Let `D` be a decomposition of `T ⊕ T'` of length `r`
with terms `a t ⊗ b t ⊗ c t`, where `r < R(T) + R(T')` and `r ≤ R(T) + ρ₃ + 2` for the rank `ρ₃`
of the third flattening of `T'`. Let `E` be the span of the second-block parts of the vectors `a t`
over the terms whose vector `b t` has a nonzero first-block part. Then `E` has dimension at most
two. Moreover, for every term whose vector `b t` vanishes on the first block, the matrix formed by
the second-block parts of `a t` and `b t` is a combination of the third-mode slices of `T'`. -/
theorem finrank_le_two_and_mem_span_slices_of_lt (T : Tensor m n k F) (T' : Tensor m' n' k' F)
    {X : Tensor (m + m') (n + n') (k + k') F} (hX : X = T.directSum T') {r : ℕ}
    (D : Decomposition X r) (hr : r ≤ tensorRank T + T'.flatThird.rank + 2)
    (hlt : r < tensorRank T + tensorRank T') :
    Module.finrank F (Submodule.span F ((fun t i => D.a t (Fin.natAdd m i)) ''
        {t | (fun j => D.b t (Fin.castAdd n' j)) ≠ 0})) ≤ 2 ∧
      ∀ t, (fun j => D.b t (Fin.castAdd n' j)) = 0 → ∃ γ : Vec k' F, ∀ i j,
        D.a t (Fin.natAdd m i) * D.b t (Fin.natAdd n j) = ∑ o, γ o * T' i j o := by
  classical
  subst hX
  have hE2 : 2 ≤ Module.finrank F (Submodule.span F ((fun t i => D.a t (Fin.natAdd m i)) ''
      {t | (fun j => D.b t (Fin.castAdd n' j)) ≠ 0})) := by
    by_contra hcon
    push Not at hcon
    have := tensorRank_add_finrank_add_tensorRank_le_of_finrank_le_one T T' D (by omega)
    omega
  let v : Fin r → (Fin (m + m') × Fin (n + n') → F) := fun t p => D.a t p.1 * D.b t p.2
  let sl : Fin k' → (Fin (m + m') × Fin (n + n') → F) :=
    fun o p => T.directSum T' p.1 p.2 (Fin.natAdd k o)
  set Zt := {t : Fin r | (fun j => D.b t (Fin.castAdd n' j)) = 0} with hZt
  set S := Submodule.span F (Set.range sl) with hS
  set W := S ⊔ Submodule.span F (v '' Zt) with hW
  have hkey : tensorRank T + Module.finrank F (Submodule.span F
      ((fun t i => D.a t (Fin.natAdd m i)) '' {t | (fun j => D.b t (Fin.castAdd n' j)) ≠ 0})) +
      Module.finrank F W ≤ r := tensorRank_add_finrank_add_finrank_slices_le T T' D
  have hSrank : T'.flatThird.rank ≤ Module.finrank F S := by
    let ρ : (Fin (m + m') × Fin (n + n') → F) →ₗ[F] (Fin m' × Fin n' → F) :=
      LinearMap.funLeft F F (fun q : Fin m' × Fin n' => (Fin.natAdd m q.1, Fin.natAdd n q.2))
    have hrow : Set.range T'.flatThird.row = ρ '' Set.range sl := by
      rw [← Set.range_comp]
      congr 1
      funext o q
      simp [ρ, sl, LinearMap.funLeft_apply, Matrix.row, Tensor.flatThird, Tensor.flatFirst,
        Tensor.cycle]
    rw [Matrix.rank_eq_finrank_span_row, hrow, ← Submodule.map_span]
    exact Submodule.finrank_map_le ρ S
  have hSW : S ≤ W := le_sup_left
  have hSW' := Submodule.finrank_mono hSW
  have hWS : S = W := Submodule.eq_of_le_of_finrank_le hSW (by omega)
  refine ⟨by omega, fun t ht => ?_⟩
  have hvt : v t ∈ S := by
    rw [hWS]
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨t, ht, rfl⟩)
  obtain ⟨γ, hγ⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hvt
  refine ⟨γ, fun i j => ?_⟩
  have := congrFun hγ (Fin.natAdd m i, Fin.natAdd n j)
  simpa [sl, v, Finset.sum_apply] using this.symm

/-- Let `T'` be a tensor whose rank is at most the rank of its third flattening plus three. Then the
rank of `T ⊕ T'` is the rank of `T` plus the rank of `T'`, for every tensor `T` over every field. -/
theorem tensorRank_directSum_of_tensorRank_le_rank_flatThird_add_three (T : Tensor m n k F)
    {T' : Tensor m' n' k' F} (h : tensorRank T' ≤ T'.flatThird.rank + 3) :
    tensorRank (T.directSum T') = tensorRank T + tensorRank T' := by
  classical
  by_cases h2 : tensorRank T' ≤ T'.flatThird.rank + 2
  · exact tensorRank_directSum_of_tensorRank_le_rank_flatThird_add_two T h2
  apply le_antisymm (tensorRank_directSum_le T T')
  by_contra hlt
  push Not at hlt
  apply h2
  obtain ⟨D⟩ := hasDecomposition_tensorRank (T.directSum T')
  set r := tensorRank (T.directSum T') with hr
  obtain ⟨hE, hQB⟩ := finrank_le_two_and_mem_span_slices_of_lt T T' rfl D (by omega) hlt
  obtain ⟨hG, hQA⟩ := finrank_le_two_and_mem_span_slices_of_lt T.swap T'.swap
    (Tensor.directSum_swap T T') D.swap (by rw [tensorRank_swap, rank_flatThird_swap]; omega)
    (by rw [tensorRank_swap, tensorRank_swap]; omega)
  set E := Submodule.span F ((fun t i => D.a t (Fin.natAdd m i)) ''
    {t | (fun j => D.b t (Fin.castAdd n' j)) ≠ 0}) with hEdef
  set G := Submodule.span F ((fun t j => D.b t (Fin.natAdd n j)) ''
    {t | (fun i => D.a t (Fin.castAdd m' i)) ≠ 0}) with hGdef
  have hG' : Module.finrank F G ≤ 2 := hG
  have hQA' : ∀ t, (fun i => D.a t (Fin.castAdd m' i)) = 0 → ∃ γ : Vec k' F, ∀ i j,
      D.a t (Fin.natAdd m i) * D.b t (Fin.natAdd n j) = ∑ o, γ o * T' i j o := by
    intro t ht
    obtain ⟨γ, hγ⟩ := hQA t ht
    exact ⟨γ, fun i j => by rw [mul_comm]; exact hγ j i⟩
  -- bases of `E` and `G`
  set dE := Module.finrank F E with hdE
  set dG := Module.finrank F G with hdG
  let bE := Module.finBasis F E
  let bG := Module.finBasis F G
  -- the matrices of the terms, restricted to the corner of the second blocks
  let q : Fin r → (Fin m' × Fin n' → F) :=
    fun t p => D.a t (Fin.natAdd m p.1) * D.b t (Fin.natAdd n p.2)
  set J := {t : Fin r | (fun i => D.a t (Fin.castAdd m' i)) = 0 ∨
    (fun j => D.b t (Fin.castAdd n' j)) = 0} with hJ
  set P := Submodule.span F (q '' J) with hP
  set Zs := Submodule.span F (Set.range T'.flatThird.row) with hZs
  have hZsdim : Module.finrank F Zs = T'.flatThird.rank := (Matrix.rank_eq_finrank_span_row _).symm
  have hrowZ : ∀ o, T'.flatThird.row o = fun p : Fin m' × Fin n' => T' p.1 p.2 o := by
    intro o
    funext p
    simp [Matrix.row, Tensor.flatThird, Tensor.flatFirst, Tensor.cycle]
  have hqZ : ∀ t ∈ J, q t ∈ Zs := by
    intro t ht
    obtain ⟨γ, hγ⟩ := ht.elim (hQA' t) (hQB t)
    have e : q t = ∑ o, γ o • T'.flatThird.row o := by
      funext p
      simp only [q, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hrowZ]
      exact hγ p.1 p.2
    rw [e]
    exact Submodule.sum_mem _ fun o _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨o, rfl⟩)
  have hPZ : P ≤ Zs := Submodule.span_le.mpr (by rintro _ ⟨t, ht, rfl⟩; exact hqZ t ht)
  -- the products of the two bases
  let gEF : Fin dE × Fin dG → (Fin m' × Fin n' → F) :=
    fun ij p => (bE ij.1 : Vec m' F) p.1 * (bG ij.2 : Vec n' F) p.2
  set EF := Submodule.span F (Set.range gEF) with hEF
  have hqEF : ∀ t ∉ J, q t ∈ EF := by
    intro t ht
    simp only [hJ, Set.mem_ofPred_eq, not_or] at ht
    have haE : (fun i => D.a t (Fin.natAdd m i)) ∈ E := Submodule.subset_span ⟨t, ht.2, rfl⟩
    have hbG : (fun j => D.b t (Fin.natAdd n j)) ∈ G := Submodule.subset_span ⟨t, ht.1, rfl⟩
    have ea := bE.sum_repr ⟨_, haE⟩
    have eb := bG.sum_repr ⟨_, hbG⟩
    have e : q t = ∑ ij : Fin dE × Fin dG,
        (bE.repr ⟨_, haE⟩ ij.1 * bG.repr ⟨_, hbG⟩ ij.2) • gEF ij := by
      funext p
      have ea' := congrArg (fun x : E => (x : Vec m' F) p.1) ea
      have eb' := congrArg (fun x : G => (x : Vec n' F) p.2) eb
      simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at ea' eb'
      simp only [q, gEF, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← ea', ← eb', Fintype.sum_prod_type, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    exact Submodule.sum_mem _ fun ij _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨ij, rfl⟩)
  -- every slice of `T'` lies in `P ⊔ EF`
  have hZPE : Zs ≤ P ⊔ EF := by
    rw [hZs, Submodule.span_le]
    rintro _ ⟨o, rfl⟩
    have e : T'.flatThird.row o = ∑ t, D.c t (Fin.natAdd k o) • q t := by
      rw [hrowZ]
      funext p
      have := D.coefficients (Fin.natAdd m p.1) (Fin.natAdd n p.2) (Fin.natAdd k o)
      rw [Tensor.directSum_right] at this
      simp only [this, q, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [e]
    refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ ?_
    by_cases ht : t ∈ J
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨t, ht, rfl⟩)
    · exact Submodule.mem_sup_right (hqEF t ht)
  have hrow : ∀ o, (fun p : Fin m' × Fin n' => T' p.1 p.2 o) ∈ Zs := by
    intro o
    rw [← hrowZ]
    exact Submodule.subset_span ⟨o, rfl⟩
  have hqrk : ∀ y ∈ q '' J, ∃ (u : Vec m' F) (w : Vec n' F), ∀ i j, y (i, j) = u i * w j := by
    rintro _ ⟨t, -, rfl⟩
    exact ⟨fun i => D.a t (Fin.natAdd m i), fun j => D.b t (Fin.natAdd n j), fun i j => rfl⟩
  have hdEG : dE * dG ≤ 4 := (Nat.mul_le_mul hE hG').trans (by norm_num)
  have hPdim := Submodule.finrank_mono hPZ
  rcases Nat.lt_or_ge (Module.finrank F P + 1) T'.flatThird.rank with hsmall | hbig
  · -- many slices outside `P`: use the whole of `EF`
    have hcover : ∀ y ∈ q '' J ∪ Set.range gEF,
        ∃ (u : Vec m' F) (w : Vec n' F), ∀ i j, y (i, j) = u i * w j := by
      rintro y (hy | ⟨ij, rfl⟩)
      · exact hqrk y hy
      · exact ⟨bE ij.1, bG ij.2, fun i j => rfl⟩
    have hR := tensorRank_le_finrank_span_of_flatThird_mem (T' := T') (q '' J ∪ Set.range gEF)
      hcover fun o => by
        rw [Submodule.span_union]
        exact hZPE (hrow o)
    have h₁ : Module.finrank F (Submodule.span F (q '' J ∪ Set.range gEF)) ≤
        Module.finrank F P + Module.finrank F EF := finrank_span_union_le (q '' J) (Set.range gEF)
    have h₂ : Module.finrank F EF ≤ Fintype.card (Fin dE × Fin dG) := finrank_span_range_le gEF
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h₂
    omega
  · by_cases hZP : Zs ≤ P
    · have hR : tensorRank T' ≤ Module.finrank F P :=
        tensorRank_le_finrank_span_of_flatThird_mem (T' := T') (q '' J) hqrk fun o => hZP (hrow o)
      omega
    · -- one slice outside `P`: one matrix of `EF`, of rank at most two, suffices
      obtain ⟨z, hzZ, hzP⟩ := IsConcreteLE.not_le_iff_exists.mp hZP
      obtain ⟨y, hy, e, he, rfl⟩ := Submodule.mem_sup.mp (hZPE hzZ)
      have heP : e ∉ P := fun h => hzP (P.add_mem hy h)
      have heZ : e ∈ Zs := by
        have := Zs.sub_mem hzZ (hPZ hy)
        rwa [add_sub_cancel_left] at this
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp he
      let w : Fin dE → Vec n' F := fun i j => ∑ l : Fin dG, c (i, l) * (bG l : Vec n' F) j
      let g : Fin dE → (Fin m' × Fin n' → F) := fun i p => (bE i : Vec m' F) p.1 * w i p.2
      have heg : e = ∑ i, g i := by
        rw [← hc]
        funext p
        simp only [g, w, gEF, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
          Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
      have hdisj : P ⊓ Submodule.span F {e} = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        obtain ⟨hxP, hxe⟩ := Submodule.mem_inf.mp hx
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxe
        by_cases ha : a = 0
        · simp [ha]
        · exact absurd ((P.smul_mem_iff ha).mp hxP) heP
      have he0 : e ≠ 0 := fun h => heP (h ▸ P.zero_mem)
      have hPe : Module.finrank F ↥(P ⊔ Submodule.span F {e}) = Module.finrank F P + 1 := by
        have := Submodule.finrank_sup_add_finrank_inf_eq P (Submodule.span F {e})
        rw [hdisj, finrank_bot, finrank_span_singleton he0] at this
        omega
      have hPeZ : P ⊔ Submodule.span F {e} ≤ Zs :=
        sup_le hPZ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr heZ))
      have hZeq : P ⊔ Submodule.span F {e} = Zs :=
        Submodule.eq_of_le_of_finrank_le hPeZ (by omega)
      have hPlt : Module.finrank F P < Module.finrank F Zs := by
        have := Submodule.finrank_mono hPeZ
        omega
      have hcover : ∀ y ∈ q '' J ∪ Set.range g,
          ∃ (u : Vec m' F) (w : Vec n' F), ∀ i j, y (i, j) = u i * w j := by
        rintro y (hy | ⟨i, rfl⟩)
        · exact hqrk y hy
        · exact ⟨bE i, w i, fun i j => rfl⟩
      have hR := tensorRank_le_finrank_span_of_flatThird_mem (T' := T') (q '' J ∪ Set.range g)
        hcover fun o => by
          rw [Submodule.span_union]
          have h₀ := hrow o
          rw [← hZeq] at h₀
          refine (sup_le_sup_left ?_ P) h₀
          rw [Submodule.span_le, Set.singleton_subset_iff, heg]
          exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨i, rfl⟩
      have h₁ : Module.finrank F (Submodule.span F (q '' J ∪ Set.range g)) ≤
          Module.finrank F P + Module.finrank F (Submodule.span F (Set.range g)) :=
        finrank_span_union_le (q '' J) (Set.range g)
      have h₂ := finrank_span_range_le (F := F) g
      rw [Fintype.card_fin] at h₂
      omega

/-- Let `T'` be a tensor whose rank is at most the rank of its first flattening plus three. Then the
rank of `T ⊕ T'` is the rank of `T` plus the rank of `T'`, for every tensor `T` over every field. -/
theorem tensorRank_directSum_of_tensorRank_le_rank_flatFirst_add_three (T : Tensor m n k F)
    {T' : Tensor m' n' k' F} (h : tensorRank T' ≤ T'.flatFirst.rank + 3) :
    tensorRank (T.directSum T') = tensorRank T + tensorRank T' := by
  have hc := tensorRank_directSum_of_tensorRank_le_rank_flatThird_add_three T.cycle
    (T' := T'.cycle) (by rw [tensorRank_cycle]; exact h)
  rwa [← Tensor.directSum_cycle, tensorRank_cycle, tensorRank_cycle, tensorRank_cycle] at hc

/-- Let `T'` be a tensor whose rank is at most the rank of its second flattening plus three. Then
the rank of `T ⊕ T'` is the rank of `T` plus the rank of `T'`, for every tensor `T` over every
field. -/
theorem tensorRank_directSum_of_tensorRank_le_rank_flatSecond_add_three (T : Tensor m n k F)
    {T' : Tensor m' n' k' F} (h : tensorRank T' ≤ T'.flatSecond.rank + 3) :
    tensorRank (T.directSum T') = tensorRank T + tensorRank T' := by
  have hc := tensorRank_directSum_of_tensorRank_le_rank_flatThird_add_three T.cycle.cycle
    (T' := T'.cycle.cycle) (by rw [tensorRank_cycle, tensorRank_cycle]; exact h)
  rwa [← Tensor.directSum_cycle, ← Tensor.directSum_cycle, tensorRank_cycle, tensorRank_cycle,
    tensorRank_cycle, tensorRank_cycle, tensorRank_cycle, tensorRank_cycle] at hc

/-- Let `T'` be a tensor whose rank is at most the rank of one of its three flattenings plus three.
Then the rank of `T ⊕ T'` is the rank of `T` plus the rank of `T'`, for every tensor `T` over every
field. -/
theorem tensorRank_directSum_of_tensorRank_le_rank_flat_add_three (T : Tensor m n k F)
    {T' : Tensor m' n' k' F}
    (h : tensorRank T' ≤ T'.flatFirst.rank + 3 ∨ tensorRank T' ≤ T'.flatSecond.rank + 3 ∨
      tensorRank T' ≤ T'.flatThird.rank + 3) :
    tensorRank (T.directSum T') = tensorRank T + tensorRank T' := by
  rcases h with h | h | h
  · exact tensorRank_directSum_of_tensorRank_le_rank_flatFirst_add_three T h
  · exact tensorRank_directSum_of_tensorRank_le_rank_flatSecond_add_three T h
  · exact tensorRank_directSum_of_tensorRank_le_rank_flatThird_add_three T h

/-! Tensors of format `3 × 2 × 2`. -/

private theorem tensorRank_le_three_of_three_two_two_aux (X : Tensor 3 2 2 F)
    (M : Matrix (Fin 2) (Fin 2) F) (hM : M 0 0 ≠ 0) (hX : ∀ i, ∑ j, ∑ o, M j o * X i j o = 0) :
    tensorRank X ≤ 3 := by
  refine tensorRank_le (r := 3)
    ⟨![fun i => X i 1 1,
        fun i => X i 0 1 - X i 1 1 * (-(M 1 0 * ((1 - M 0 1) / M 0 0) + M 1 1)),
        fun i => X i 1 0 - X i 1 1 * ((1 - M 0 1) / M 0 0)],
      ![![-(M 1 0 * ((1 - M 0 1) / M 0 0) + M 1 1), 1], ![1, 0], ![-(M 1 0 / M 0 0), 1]],
      ![![(1 - M 0 1) / M 0 0, 1], ![-(M 0 1 / M 0 0), 1], ![1, 0]], ?_⟩
  intro i j o
  have h := hX i
  simp only [Fin.sum_univ_two] at h
  fin_cases j <;> fin_cases o <;> simp [Fin.sum_univ_three]
  field_simp
  linear_combination (M 0 0) * h

/-- Every tensor of format `3 × 2 × 2` has rank at most three, over every field. -/
theorem tensorRank_le_three_of_three_two_two (X : Tensor 3 2 2 F) : tensorRank X ≤ 3 := by
  classical
  -- a nonzero matrix orthogonal to the three slices
  let f : Fin 2 × Fin 2 → Fin 3 := fun p => if p = (0, 0) then 0 else if p = (0, 1) then 1 else 2
  let A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) F :=
    fun p q => if p = (1, 1) then 0 else X (f p) q.1 q.2
  have hA : A.det = 0 := Matrix.det_eq_zero_of_row_eq_zero (1, 1) fun q => by simp [A]
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hA
  have hX : ∀ i, ∑ j, ∑ o, v (j, o) * X i j o = 0 := by
    intro i
    obtain ⟨p, hp1, rfl⟩ : ∃ p : Fin 2 × Fin 2, p ≠ (1, 1) ∧ f p = i := by
      fin_cases i
      · exact ⟨(0, 0), by decide, rfl⟩
      · exact ⟨(0, 1), by decide, rfl⟩
      · exact ⟨(1, 0), by decide, rfl⟩
    have e := congrFun hv p
    simp only [Matrix.mulVec, dotProduct, A, hp1, ite_false, Pi.zero_apply] at e
    rw [← e, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun o _ => mul_comm _ _
  obtain ⟨a, b, hab⟩ : ∃ a b, v (a, b) ≠ 0 := by
    by_contra! H
    exact hv0 (funext fun p => H p.1 p.2)
  set σ := Equiv.swap (0 : Fin 2) a with hσ
  set τ := Equiv.swap (0 : Fin 2) b with hτ
  have h := tensorRank_le_three_of_three_two_two_aux (X.reindex (Equiv.refl (Fin 3)) σ τ)
    (fun j o => v (σ j, τ o)) (by simpa [hσ, hτ] using hab) fun i => by
      have e : ∑ j, ∑ o, v (σ j, τ o) * X i (σ j) (τ o) = ∑ j, ∑ o, v (j, o) * X i j o := by
        rw [← Equiv.sum_comp σ (fun j => ∑ o, v (j, o) * X i j o)]
        exact Finset.sum_congr rfl fun j _ =>
          Equiv.sum_comp τ (fun o => v (σ j, o) * X i (σ j) o)
      exact e.trans (hX i)
  rwa [tensorRank_reindex_eq] at h

/-- Let `T'` be a tensor whose first flattening has rank at most three and whose second and third
flattenings have rank at most two. Then the rank of `T'` is at most three, over every field. -/
theorem tensorRank_le_three_of_rank_flat_le_three_two_two {T' : Tensor m' n' k' F}
    (h₁ : T'.flatFirst.rank ≤ 3) (h₂ : T'.flatSecond.rank ≤ 2) (h₃ : T'.flatThird.rank ≤ 2) :
    tensorRank T' ≤ 3 := by
  by_cases h₁' : T'.flatFirst.rank ≤ 2
  · exact tensorRank_le_three_of_rank_flat_le_two h₁' h₂ h₃
  obtain ⟨-, b₂, -⟩ := tensorRank_le_mul_rank_flat T'
  by_cases hsmall : T'.flatSecond.rank ≤ 1 ∨ T'.flatThird.rank ≤ 1
  · rcases hsmall with s | s
    · exact b₂.trans ((Nat.mul_le_mul s h₃).trans (by norm_num))
    · exact b₂.trans ((Nat.mul_le_mul h₂ s).trans (by norm_num))
  push Not at hsmall
  obtain ⟨Y, hY⟩ := exists_equivalent_of_rank_flat T' (a := 3) (b := 2) (c := 2) (by omega)
    (by omega) (by omega)
  exact hY.tensorRank_eq.le.trans (tensorRank_le_three_of_three_two_two Y)

/-! Tensors of format `3 × 3 × 3`. -/

private theorem rank_add_one_le_of_mulVec_eq_zero₇ {ι : Type*} [Fintype ι] {q : ℕ}
    (A : Matrix ι (Fin q) F) {z : Vec q F} (hz : z ≠ 0) (hAz : A *ᵥ z = 0) : A.rank + 1 ≤ q := by
  have h₁ := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have h₂ : 0 < Module.finrank F (LinearMap.ker A.mulVecLin) := by
    refine Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨z, ?_⟩, ?_⟩
    · simpa [LinearMap.mem_ker] using hAz
    · simpa using hz
  rw [Module.finrank_fin_fun] at h₁
  unfold Matrix.rank
  omega

/-- The matrices annihilated by the vector `h` on the left and by the vector `k` on the right. -/
private def annihSpace (h k : Vec 3 F) : Submodule F (Matrix (Fin 3) (Fin 3) F) where
  carrier := {X | h ᵥ* X = 0 ∧ X *ᵥ k = 0}
  add_mem' := by
    rintro X Y ⟨hX₁, hX₂⟩ ⟨hY₁, hY₂⟩
    exact ⟨by rw [Matrix.vecMul_add, hX₁, hY₁, add_zero],
      by rw [Matrix.add_mulVec, hX₂, hY₂, add_zero]⟩
  zero_mem' := ⟨Matrix.vecMul_zero _, Matrix.zero_mulVec _⟩
  smul_mem' := by
    rintro c X ⟨hX₁, hX₂⟩
    exact ⟨by rw [Matrix.vecMul_smul, hX₁, smul_zero], by rw [Matrix.smul_mulVec, hX₂, smul_zero]⟩

private theorem vecMulVec_mulVec₇ (u v w : Vec 3 F) : vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Let `Y` be a tensor of format `3 × 3 × 3`, let `h` and `k` be nonzero vectors, and let
`u s ⊗ w s` be three matrices of rank at most one. Suppose that every first-mode slice of `Y` is a
combination of the three matrices `u s ⊗ w s` plus a matrix `Z` with `h Z = 0` and `Z k = 0`. Then
the rank of `Y` is at most six. -/
private theorem tensorRank_le_six_of_slices_mem_sup (Y : Tensor 3 3 3 F) (h k : Vec 3 F)
    (hh : h ≠ 0) (hk : k ≠ 0) (u w : Fin 3 → Vec 3 F)
    (hY : ∀ i, Matrix.of (fun j o => Y i j o) ∈
      Submodule.span F (Set.range fun s => vecMulVec (u s) (w s)) ⊔ annihSpace h k) :
    tensorRank Y ≤ 6 := by
  classical
  choose y hy z hz hyz using fun i => Submodule.mem_sup.mp (hY i)
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun F).mp (hy i)
  let Z : Tensor 3 3 3 F := fun i j o => z i j o
  have hYZ : Y = ∑ s, Tensor.pure (fun i => c i s) (u s) (w s) + Z := by
    funext i j o
    have e := congrFun (congrFun (hyz i) j) o
    rw [← hc i] at e
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
      smul_eq_mul, Matrix.of_apply] at e
    simp only [Pi.add_apply, Finset.sum_apply, Tensor.pure, Z]
    rw [← e]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by ring
  have h₁ : tensorRank (∑ s, Tensor.pure (fun i => c i s) (u s) (w s)) ≤ 3 := by
    have := tensorRank_le_iff.mpr (hasDecomposition_of_finsetSum (Finset.univ : Finset (Fin 3))
      (fun s i => c i s) u w rfl)
    simpa using this
  have hZ₂ : Z.flatSecond.rank ≤ 2 := by
    have e : Z.flatSecondᵀ *ᵥ h = 0 := by
      funext p
      have := congrFun (hz p.2).1 p.1
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at this
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Tensor.flatSecond,
        Tensor.flatFirst, Tensor.cycle, Pi.zero_apply, Z]
      rw [← this]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have := rank_add_one_le_of_mulVec_eq_zero₇ _ hh e
    rw [Matrix.rank_transpose] at this
    omega
  have hZ₃ : Z.flatThird.rank ≤ 2 := by
    have e : Z.flatThirdᵀ *ᵥ k = 0 := by
      funext p
      have := congrFun (hz p.1).2 p.2
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Tensor.flatThird,
        Tensor.flatFirst, Tensor.cycle, Pi.zero_apply, Z]
      exact this
    have := rank_add_one_le_of_mulVec_eq_zero₇ _ hk e
    rw [Matrix.rank_transpose] at this
    omega
  have hZ₁ : Z.flatFirst.rank ≤ 3 := (Matrix.rank_le_card_height _).trans (Fintype.card_fin 3).le
  have h₂ := tensorRank_le_three_of_rank_flat_le_three_two_two hZ₁ hZ₂ hZ₃
  rw [hYZ]
  exact (tensorRank_add_le _ _).trans (by omega)

private theorem exists_dotProduct_eq_one₇ {β : Vec 3 F} (hβ : β ≠ 0) :
    ∃ w : Vec 3 F, β ⬝ᵥ w = 1 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, β i ≠ 0 := by
    by_contra! H
    exact hβ (funext H)
  refine ⟨(β i)⁻¹ • Pi.single i 1, ?_⟩
  rw [dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul, inv_mul_cancel₀ hi]

/-- The clearing step for a singular slice. Let `h` and `k` be vectors, and let `κ` and
`η` be vectors with `h · κ = 1` and `η · k = 1`. For a matrix `M`, put `c := h · (M k)`,
`u := M k + (1 - c) κ` and `w := h M + (1 - c) η`. Then `M - u ⊗ w + (1 - c) κ ⊗ η` is annihilated
by `h` on the left and by `k` on the right. -/
private theorem clear_mem_annihSpace (M : Matrix (Fin 3) (Fin 3) F) (h k κ η : Vec 3 F)
    (hκ : h ⬝ᵥ κ = 1) (hη : η ⬝ᵥ k = 1) :
    M - vecMulVec (M *ᵥ k + (1 - h ⬝ᵥ (M *ᵥ k)) • κ) (h ᵥ* M + (1 - h ⬝ᵥ (M *ᵥ k)) • η) +
      (1 - h ⬝ᵥ (M *ᵥ k)) • vecMulVec κ η ∈ annihSpace h k := by
  set c := h ⬝ᵥ (M *ᵥ k) with hc
  refine ⟨?_, ?_⟩
  · rw [Matrix.vecMul_add, Matrix.vecMul_sub, Matrix.vecMul_smul, vecMul_vecMulVec,
      vecMul_vecMulVec, dotProduct_add, dotProduct_smul, hκ, ← hc]
    module
  · rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec₇,
      vecMulVec_mulVec₇, add_dotProduct, smul_dotProduct, hη, ← Matrix.dotProduct_mulVec, ← hc]
    module

private theorem tensorRank_le_six_of_det_eq_zero_aux (Y : Tensor 3 3 3 F) (β : Vec 3 F)
    (hβ : β 0 ≠ 0) (hdet : (Matrix.of fun j o => ∑ i, β i * Y i j o).det = 0) :
    tensorRank Y ≤ 6 := by
  classical
  set S : Matrix (Fin 3) (Fin 3) F := Matrix.of fun j o => ∑ i, β i * Y i j o with hS
  obtain ⟨k, hk0, hSk⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  obtain ⟨h, hh0, hhS⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  obtain ⟨κ, hκ⟩ := exists_dotProduct_eq_one₇ hh0
  obtain ⟨η, hη⟩ : ∃ η : Vec 3 F, η ⬝ᵥ k = 1 := by
    obtain ⟨η, hη⟩ := exists_dotProduct_eq_one₇ hk0
    exact ⟨η, by rw [dotProduct_comm]; exact hη⟩
  set B : Matrix (Fin 3) (Fin 3) F := Matrix.of fun j o => Y 1 j o with hB
  set C : Matrix (Fin 3) (Fin 3) F := Matrix.of fun j o => Y 2 j o with hC
  let u : Fin 3 → Vec 3 F := ![B *ᵥ k + (1 - h ⬝ᵥ (B *ᵥ k)) • κ,
    C *ᵥ k + (1 - h ⬝ᵥ (C *ᵥ k)) • κ, κ]
  let w : Fin 3 → Vec 3 F := ![h ᵥ* B + (1 - h ⬝ᵥ (B *ᵥ k)) • η,
    h ᵥ* C + (1 - h ⬝ᵥ (C *ᵥ k)) • η, η]
  have hmem : ∀ (M : Matrix (Fin 3) (Fin 3) F) (s : Fin 3), s ≠ 2 → u s = M *ᵥ k +
      (1 - h ⬝ᵥ (M *ᵥ k)) • κ → w s = h ᵥ* M + (1 - h ⬝ᵥ (M *ᵥ k)) • η →
      M ∈ Submodule.span F (Set.range fun s => vecMulVec (u s) (w s)) ⊔ annihSpace h k := by
    intro M s _ hu hw
    have hcl := clear_mem_annihSpace M h k κ η hκ hη
    rw [← hu, ← hw] at hcl
    have e : M = (vecMulVec (u s) (w s) - (1 - h ⬝ᵥ (M *ᵥ k)) • vecMulVec (u 2) (w 2)) +
        (M - vecMulVec (u s) (w s) + (1 - h ⬝ᵥ (M *ᵥ k)) • vecMulVec κ η) := by
      simp only [u, w, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      abel
    rw [e]
    exact Submodule.add_mem_sup (Submodule.sub_mem _ (Submodule.subset_span ⟨s, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))) hcl
  have hBm := hmem B 0 (by decide) rfl rfl
  have hCm := hmem C 1 (by decide) rfl rfl
  have hSm : S ∈ Submodule.span F (Set.range fun s => vecMulVec (u s) (w s)) ⊔ annihSpace h k :=
    Submodule.mem_sup_right ⟨hhS, hSk⟩
  have hY0 : Matrix.of (fun j o => Y 0 j o) =
      (β 0)⁻¹ • (S - β 1 • B - β 2 • C) := by
    ext j o
    simp only [hS, hB, hC, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Fin.sum_univ_three,
      Matrix.of_apply]
    field_simp
    ring
  apply tensorRank_le_six_of_slices_mem_sup Y h k hh0 hk0 u w
  intro i
  fin_cases i
  · change Matrix.of (fun j o => Y 0 j o) ∈ _
    rw [hY0]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.sub_mem _ hSm
      (Submodule.smul_mem _ _ hBm)) (Submodule.smul_mem _ _ hCm))
  · exact hBm
  · exact hCm

/-- Let `Y` be a tensor of format `3 × 3 × 3` such that some nonzero combination of its first-mode
slices is a singular matrix. Then the rank of `Y` is at most six, over every field. -/
theorem tensorRank_le_six_of_det_eq_zero (Y : Tensor 3 3 3 F) (β : Vec 3 F) (hβ : β ≠ 0)
    (hdet : (Matrix.of fun j o => ∑ i, β i * Y i j o).det = 0) :
    tensorRank Y ≤ 6 := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i, β i ≠ 0 := by
    by_contra! H
    exact hβ (funext H)
  set σ := Equiv.swap (0 : Fin 3) i₀ with hσ
  have h := tensorRank_le_six_of_det_eq_zero_aux
    (Y.reindex σ (Equiv.refl (Fin 3)) (Equiv.refl (Fin 3))) (β ∘ σ) (by simpa [hσ] using hi₀)
    (by
      have e : (Matrix.of fun j o => ∑ i, (β ∘ σ) i *
          Y.reindex σ (Equiv.refl (Fin 3)) (Equiv.refl (Fin 3)) i j o) =
          Matrix.of fun j o => ∑ i, β i * Y i j o := by
        ext j o
        exact Equiv.sum_comp σ (fun i => β i * Y i j o)
      rw [e]
      exact hdet)
  rwa [tensorRank_reindex_eq] at h

/-- The clearing step for invertible slices. Let `v` be a vector and `φ` a vector
with `φ · v = 1`, and let `M` be a matrix with `φ · (M v) = 0`. Then the matrix
`M - (v + M v) ⊗ (φ + φ M) + v ⊗ φ` is annihilated by `φ` on the left and by `v` on the right. -/
private theorem clear_mem_annihSpace' (M : Matrix (Fin 3) (Fin 3) F) (φ v : Vec 3 F)
    (hφv : φ ⬝ᵥ v = 1) (hM : φ ⬝ᵥ (M *ᵥ v) = 0) :
    M - vecMulVec (v + M *ᵥ v) (φ + φ ᵥ* M) + vecMulVec v φ ∈ annihSpace φ v := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.vecMul_add, Matrix.vecMul_sub, vecMul_vecMulVec, vecMul_vecMulVec, dotProduct_add,
      hφv, hM]
    module
  · rw [Matrix.add_mulVec, Matrix.sub_mulVec, vecMulVec_mulVec₇, vecMulVec_mulVec₇, add_dotProduct,
      hφv, ← Matrix.dotProduct_mulVec, hM]
    module

private theorem one_sub_mem_annihSpace (φ v : Vec 3 F) (hφv : φ ⬝ᵥ v = 1) :
    1 - vecMulVec v φ ∈ annihSpace φ v := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.vecMul_sub, Matrix.vecMul_one, vecMul_vecMulVec, hφv, one_smul, sub_self]
  · rw [Matrix.sub_mulVec, Matrix.one_mulVec, vecMulVec_mulVec₇, hφv, one_smul, sub_self]

/-- Let `Y` be a tensor of format `3 × 3 × 3` such that every nonzero combination of its
first-mode slices is an invertible matrix. Then the rank of `Y` is at most six, over every field. -/
theorem tensorRank_le_six_of_forall_det_ne_zero (Y : Tensor 3 3 3 F)
    (hY : ∀ β : Vec 3 F, β ≠ 0 → (Matrix.of fun j o => ∑ i, β i * Y i j o).det ≠ 0) :
    tensorRank Y ≤ 6 := by
  classical
  set A : Matrix (Fin 3) (Fin 3) F := Matrix.of fun j o => Y 0 j o with hA
  have hsingle : (Pi.single 0 1 : Vec 3 F) ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp at this
  have hAdet : A.det ≠ 0 := by
    have h := hY (Pi.single 0 1) hsingle
    have e : (Matrix.of fun j o => ∑ i, (Pi.single 0 1 : Vec 3 F) i * Y i j o) = A := by
      ext j o
      simp [hA, Pi.single_apply]
    rwa [e] at h
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hAdet
  -- normalize the first slice to the identity
  set Y' : Tensor 3 3 3 F := Tensor.mapSecond A⁻¹ Y with hY'
  have hle : tensorRank Y ≤ tensorRank Y' := by
    have e : Y = Tensor.mapSecond A Y' := by
      rw [hY', Tensor.mapSecond_mapSecond, Matrix.mul_nonsing_inv _ hAu, Tensor.mapSecond_one]
    have h := tensorRank_transform_le Y' (1 : Matrix (Fin 3) (Fin 3) F) A
      (1 : Matrix (Fin 3) (Fin 3) F)
    rw [Tensor.transform, Tensor.mapThird_one, Tensor.mapFirst_one, ← e] at h
    exact h
  have hslice : ∀ β : Vec 3 F, (Matrix.of fun j o => ∑ i, β i * Y' i j o) =
      A⁻¹ * Matrix.of fun j o => ∑ i, β i * Y i j o := by
    intro β
    ext j o
    simp only [hY', Tensor.mapSecond, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j' _ => by ring
  have hY'det : ∀ β : Vec 3 F, β ≠ 0 → (Matrix.of fun j o => ∑ i, β i * Y' i j o).det ≠ 0 := by
    intro β hβ
    rw [hslice, Matrix.det_mul]
    exact mul_ne_zero (Matrix.isUnit_nonsing_inv_det A hAu).ne_zero (hY β hβ)
  have hI : ∀ j o, Y' 0 j o = (1 : Matrix (Fin 3) (Fin 3) F) j o := by
    intro j o
    have h := congrFun (congrFun (hslice (Pi.single 0 1)) j) o
    have e : (Matrix.of fun j o => ∑ i, (Pi.single 0 1 : Vec 3 F) i * Y i j o) = A := by
      ext j o
      simp [hA, Pi.single_apply]
    rw [e, Matrix.nonsing_inv_mul _ hAu] at h
    simpa [Pi.single_apply, Fin.sum_univ_three] using h
  set B : Matrix (Fin 3) (Fin 3) F := Matrix.of fun j o => Y' 1 j o with hB
  set C : Matrix (Fin 3) (Fin 3) F := Matrix.of fun j o => Y' 2 j o with hC
  set v : Vec 3 F := Pi.single 0 1 with hv
  -- `v` is not a combination of `B v` and `C v`
  have hvnot : v ∉ Submodule.span F {B *ᵥ v, C *ᵥ v} := by
    intro hmem
    obtain ⟨s, t, hst⟩ := Submodule.mem_span_pair.mp hmem
    have hβ : (![1, -s, -t] : Vec 3 F) ≠ 0 := by
      intro h0
      have := congrFun h0 0
      simp at this
    apply hY'det ![1, -s, -t] hβ
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨v, hsingle, ?_⟩
    have e : (Matrix.of fun j o => ∑ i, (![1, -s, -t] : Vec 3 F) i * Y' i j o) =
        1 - s • B - t • C := by
      ext j o
      simp only [Matrix.of_apply, Fin.sum_univ_three, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, hB, hC, ← hI j o]
      simp
      ring
    rw [e, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, sub_sub, sub_eq_zero]
    exact hst.symm
  obtain ⟨f, hfv, hker⟩ := Submodule.exists_le_ker_of_notMem hvnot
  set φ : Vec 3 F := (f v)⁻¹ • fun j => f (fun j' => if j = j' then 1 else 0) with hφdef
  have hφ : ∀ x, φ ⬝ᵥ x = (f v)⁻¹ * f x := by
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ f x]
    simp only [hφdef, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hφv : φ ⬝ᵥ v = 1 := by rw [hφ, inv_mul_cancel₀ hfv]
  have hφB : φ ⬝ᵥ (B *ᵥ v) = 0 := by
    rw [hφ, LinearMap.mem_ker.mp (hker (Submodule.subset_span (Set.mem_insert _ _))), mul_zero]
  have hφC : φ ⬝ᵥ (C *ᵥ v) = 0 := by
    rw [hφ, LinearMap.mem_ker.mp (hker (Submodule.subset_span
      (Set.mem_insert_of_mem _ (Set.mem_singleton _)))), mul_zero]
  have hφ0 : φ ≠ 0 := by
    intro h0
    rw [h0, zero_dotProduct] at hφv
    exact zero_ne_one hφv
  let u : Fin 3 → Vec 3 F := ![v, v + B *ᵥ v, v + C *ᵥ v]
  let w : Fin 3 → Vec 3 F := ![φ, φ + φ ᵥ* B, φ + φ ᵥ* C]
  have hR : ∀ s : Fin 3, vecMulVec (u s) (w s) ∈
      Submodule.span F (Set.range fun s => vecMulVec (u s) (w s)) := fun s =>
    Submodule.subset_span ⟨s, rfl⟩
  have hmem : ∀ (M : Matrix (Fin 3) (Fin 3) F) (s : Fin 3), φ ⬝ᵥ (M *ᵥ v) = 0 →
      u s = v + M *ᵥ v → w s = φ + φ ᵥ* M →
      M ∈ Submodule.span F (Set.range fun s => vecMulVec (u s) (w s)) ⊔ annihSpace φ v := by
    intro M s hM hu hw
    have hcl := clear_mem_annihSpace' M φ v hφv hM
    rw [← hu, ← hw] at hcl
    have e : M = (vecMulVec (u s) (w s) - vecMulVec (u 0) (w 0)) +
        (M - vecMulVec (u s) (w s) + vecMulVec v φ) := by
      simp only [u, w, Matrix.cons_val_zero]
      abel
    rw [e]
    exact Submodule.add_mem_sup (Submodule.sub_mem _ (hR s) (hR 0)) hcl
  apply hle.trans
  apply tensorRank_le_six_of_slices_mem_sup Y' φ v hφ0 hsingle u w
  intro i
  fin_cases i
  · change Matrix.of (fun j o => Y' 0 j o) ∈ _
    have e : Matrix.of (fun j o => Y' 0 j o) = vecMulVec (u 0) (w 0) + (1 - vecMulVec v φ) := by
      ext j o
      simp only [Matrix.of_apply, hI j o, Matrix.add_apply, Matrix.sub_apply, u, w,
        Matrix.cons_val_zero]
      abel
    rw [e]
    exact Submodule.add_mem_sup (hR 0) (one_sub_mem_annihSpace φ v hφv)
  · exact hmem B 1 hφB rfl rfl
  · exact hmem C 2 hφC rfl rfl

/-- Every tensor of format `3 × 3 × 3` has rank at most six, over every field. The bound is due to
Lavrauw, Pavan and Zanella, Linear Multilinear Algebra 61(5) (2013) 646–652,
doi:10.1080/03081087.2012.701299. -/
theorem tensorRank_le_six_of_three_three_three (Y : Tensor 3 3 3 F) : tensorRank Y ≤ 6 := by
  by_cases h : ∃ β : Vec 3 F, β ≠ 0 ∧ (Matrix.of fun j o => ∑ i, β i * Y i j o).det = 0
  · obtain ⟨β, hβ, hdet⟩ := h
    exact tensorRank_le_six_of_det_eq_zero Y β hβ hdet
  · push Not at h
    exact tensorRank_le_six_of_forall_det_ne_zero Y h

/-- Let `T'` be a tensor whose three flattenings have rank at most three. Then the rank of `T'` is
at most six, over every field. -/
theorem tensorRank_le_six_of_rank_flat_le_three {T' : Tensor m' n' k' F}
    (h₁ : T'.flatFirst.rank ≤ 3) (h₂ : T'.flatSecond.rank ≤ 3) (h₃ : T'.flatThird.rank ≤ 3) :
    tensorRank T' ≤ 6 := by
  by_cases s₃ : T'.flatThird.rank ≤ 2
  · exact (tensorRank_le_five_of_rank_flat_le h₁ h₂ s₃).trans (by norm_num)
  by_cases s₁ : T'.flatFirst.rank ≤ 2
  · have := tensorRank_le_five_of_rank_flat_le (T' := T'.cycle) h₂ h₃ s₁
    rw [tensorRank_cycle] at this
    omega
  by_cases s₂ : T'.flatSecond.rank ≤ 2
  · have := tensorRank_le_five_of_rank_flat_le (T' := T'.cycle.cycle) h₃ h₁ s₂
    rw [tensorRank_cycle, tensorRank_cycle] at this
    omega
  obtain ⟨Y, hY⟩ := exists_equivalent_of_rank_flat T' (a := 3) (b := 3) (c := 3) (by omega)
    (by omega) (by omega)
  exact hY.tensorRank_eq.le.trans (tensorRank_le_six_of_three_three_three Y)

/-! Summands of rank seven. -/

/-- Let `T'` be a tensor of rank at most seven. Then the rank of `T ⊕ T'` is the rank of `T` plus
the rank of `T'`, for every tensor `T` over every field. -/
theorem tensorRank_directSum_of_tensorRank_le_seven (T : Tensor m n k F) {T' : Tensor m' n' k' F}
    (h : tensorRank T' ≤ 7) : tensorRank (T.directSum T') = tensorRank T + tensorRank T' := by
  by_cases hbig : 4 ≤ T'.flatFirst.rank ∨ 4 ≤ T'.flatSecond.rank ∨ 4 ≤ T'.flatThird.rank
  · apply tensorRank_directSum_of_tensorRank_le_rank_flat_add_three T
    omega
  push Not at hbig
  obtain ⟨b₁, b₂, b₃⟩ := hbig
  exact tensorRank_directSum_of_tensorRank_le_six T
    (tensorRank_le_six_of_rank_flat_le_three (by omega) (by omega) (by omega))

/-- Let `T` be a tensor of rank at most seven. Then the rank of `T ⊕ T'` is the rank of `T` plus the
rank of `T'`, for every tensor `T'` over every field. -/
theorem tensorRank_directSum_of_tensorRank_le_seven_left {T : Tensor m n k F}
    (T' : Tensor m' n' k' F) (h : tensorRank T ≤ 7) :
    tensorRank (T.directSum T') = tensorRank T + tensorRank T' := by
  rw [← tensorRank_directSum_comm, tensorRank_directSum_of_tensorRank_le_seven T' h, add_comm]

/-- Additivity holds over every field whenever one of the two summands has rank at most seven. If
the smaller of the ranks of `T` and `T'` is at most seven, then the rank of `T ⊕ T'` is the rank of
`T` plus the rank of `T'`. -/
theorem tensorRank_directSum_of_min_le_seven (T : Tensor m n k F) (T' : Tensor m' n' k' F)
    (h : min (tensorRank T) (tensorRank T') ≤ 7) :
    tensorRank (T.directSum T') = tensorRank T + tensorRank T' := by
  rcases le_total (tensorRank T) (tensorRank T') with hle | hle
  · exact tensorRank_directSum_of_tensorRank_le_seven_left T' (by omega)
  · exact tensorRank_directSum_of_tensorRank_le_seven T (by omega)

end Field

end OpenTanuki
