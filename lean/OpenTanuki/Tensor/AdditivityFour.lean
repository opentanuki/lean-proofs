import OpenTanuki.Tensor.Additivity

/-! Additivity of the tensor rank for a summand of rank four. Write `T ⊕ T'` for the direct sum
of two tensors and `R` for the tensor rank. The flattening bound gives
`R(T ⊕ T') ≥ R(T) + ρ` for the rank `ρ` of any flattening of `T'`, so additivity holds when `R(T')`
equals the rank of a flattening. This module proves the next case: additivity holds whenever
`R(T')` is at most the rank of some flattening plus one, over every field.

The argument is a substitution in a hyperplane of slices. Let `ρ` be the rank of the first
flattening of `T'`, and let `S` be the span of the first-mode slices of `T'`, a space of matrices of
dimension `ρ`. If the matrices of rank at most one in `S` spanned `S`, then `S` would have a basis of
such matrices and `R(T')` would be at most `ρ`. Hence, when `R(T') > ρ`, a hyperplane `H` of `S`
contains every matrix of rank at most one in `S`. Substituting a basis of `H` removes `ρ - 1` terms
from a decomposition of `T ⊕ T'`, and a slice from `S` outside `H` remains, together with `T`. That
slice has rank at least two, so a second substitution, in the second mode, removes two more terms,
and `R(T ⊕ T') ≥ R(T) + ρ + 1`.

For a summand `T'` of rank four, this result and the flattening bound give additivity unless all
three flattenings of `T'` have rank at most two. In that case `T'` is the image of a tensor of format
`2 × 2 × 2`, and every such tensor has rank at most three over every field: if some nonzero
combination of its two slices is singular, the tensor splits into a pure tensor and a pencil of rank
two, and otherwise the first slice is invertible and an explicit decomposition of length three
applies. Hence the rank is additive whenever one summand has rank at most four. The proof uses no
lemma beyond the substitution method and linear algebra. -/

namespace OpenTanuki

open Finset Matrix

variable {m n k m' n' k' : ℕ}

section Field

variable {F : Type*} [Field F]

/-! Entries of a direct sum and relabeling of blocks. -/

private theorem directSum_apply_natAdd_castAdd' (T : Tensor m n k F) (T' : Tensor m' n' k' F)
    (x : Fin (m + m')) (j : Fin n') (o : Fin k) :
    T.directSum T' x (Fin.natAdd n j) (Fin.castAdd k' o) = 0 := by
  induction x using Fin.addCases <;> simp [Tensor.directSum]

private theorem directSum_apply_natAdd_castAdd_castAdd' (T : Tensor m n k F)
    (T' : Tensor m' n' k' F) (i : Fin m') (j : Fin n) (o : Fin k) :
    T.directSum T' (Fin.natAdd m i) (Fin.castAdd n' j) (Fin.castAdd k' o) = 0 := by
  simp [Tensor.directSum]

private theorem cast_assoc_castAdd_castAdd {a b c : ℕ} (i : Fin a) :
    Fin.cast (Nat.add_assoc a b c) (Fin.castAdd c (Fin.castAdd b i)) = Fin.castAdd (b + c) i :=
  Fin.ext (by simp)

private theorem cast_assoc_castAdd_natAdd {a b c : ℕ} (i : Fin b) :
    Fin.cast (Nat.add_assoc a b c) (Fin.castAdd c (Fin.natAdd a i)) =
      Fin.natAdd a (Fin.castAdd c i) :=
  Fin.ext (by simp)

private theorem cast_assoc_natAdd {a b c : ℕ} (i : Fin c) :
    Fin.cast (Nat.add_assoc a b c) (Fin.natAdd (a + b) i) = Fin.natAdd a (Fin.natAdd b i) :=
  Fin.ext (by simp [Nat.add_assoc])

/-! A substitution in the second mode that keeps the first block. -/

/-- A substitution in the second block of the second mode. Let `Y` be a tensor whose three modes
are split into first blocks of sizes `m`, `n`, `k` and second blocks of sizes `p`, `n'`, `k'`.
Suppose that the three first blocks of `Y` form the tensor `T`, and that `Y` vanishes at every
entry whose first and third indices lie in the first blocks and whose second index lies in the
second block. Then the rank of `Y` is at least the rank of `T` plus the rank of the second
flattening of the tensor formed by the three second blocks of `Y`. -/
theorem tensorRank_add_rank_flatSecond_le_of_vanish (T : Tensor m n k F) {p : ℕ}
    (Y : Tensor (m + p) (n + n') (k + k') F)
    (h₁ : ∀ i j o, Y (Fin.castAdd p i) (Fin.castAdd n' j) (Fin.castAdd k' o) = T i j o)
    (h₂ : ∀ i j o, Y (Fin.castAdd p i) (Fin.natAdd n j) (Fin.castAdd k' o) = 0) :
    tensorRank T + (Y.reindex (Fin.natAdd m) (Fin.natAdd n) (Fin.natAdd k)).flatSecond.rank ≤
      tensorRank Y := by
  obtain ⟨P, hP, h⟩ := exists_blockSubstitution Y.cycle
  have e₁ : (Tensor.mapFirst P Y.cycle).reindex id (Fin.castAdd k') (Fin.castAdd p) =
      T.cycle := by
    funext j o i
    simp [Tensor.reindex, Tensor.mapFirst, Fin.sum_univ_add, hP, Tensor.cycle, h₁, h₂]
  have h₃ := tensorRank_reindex_le (Tensor.mapFirst P Y.cycle) id (Fin.castAdd k')
    (Fin.castAdd p)
  rw [e₁, tensorRank_cycle] at h₃
  have h₄ := rank_flatFirst_reindex_le (Y.cycle.reindex (Fin.natAdd n) id id) (Fin.natAdd k)
    (Fin.natAdd m)
  have e₂ : (Y.cycle.reindex (Fin.natAdd n) id id).reindex id (Fin.natAdd k) (Fin.natAdd m) =
      (Y.reindex (Fin.natAdd m) (Fin.natAdd n) (Fin.natAdd k)).cycle := rfl
  rw [e₂] at h₄
  rw [tensorRank_cycle] at h
  unfold Tensor.flatSecond
  omega

/-! Substitution of a hyperplane of slices. -/

/-- The substitution of all slices but one. Let `T''` be a tensor of format
`(1 + q) × n' × k'` whose last `q` first-mode slices are linearly independent. Suppose that no
combination of the slices in which the first slice has coefficient one is a matrix of rank at most
one. Then the rank of `T ⊕ T''` is at least the rank of `T` plus `q + 2`, for every tensor `T`. -/
theorem tensorRank_add_le_directSum_of_slices (T : Tensor m n k F) {q : ℕ}
    (T'' : Tensor (1 + q) n' k' F)
    (hind : q ≤ (T''.reindex (Fin.natAdd 1) id id).flatFirst.rank)
    (hgood : ∀ (c : Vec q F) (u : Vec n' F) (v : Vec k' F),
      (∀ j o, T'' (Fin.castAdd q 0) j o + ∑ l, c l * T'' (Fin.natAdd 1 l) j o = u j * v o) →
        False) :
    tensorRank T + (q + 2) ≤ tensorRank (T.directSum T'') := by
  set X : Tensor ((m + 1) + q) (n + n') (k + k') F :=
    (T.directSum T'').reindex (Fin.cast (Nat.add_assoc m 1 q)) id id with hX
  have hXle : tensorRank X ≤ tensorRank (T.directSum T'') := tensorRank_reindex_le _ _ _ _
  obtain ⟨P, hP, h⟩ := exists_blockSubstitution X
  -- the substituted block holds the last `q` slices of `T''`
  have e₁ : (X.reindex (Fin.natAdd (m + 1)) id id).reindex id (Fin.natAdd n) (Fin.natAdd k) =
      T''.reindex (Fin.natAdd 1) id id := by
    funext l j o
    simp [hX, Tensor.reindex, cast_assoc_natAdd]
  have h₁ := rank_flatFirst_reindex_le (X.reindex (Fin.natAdd (m + 1)) id id) (Fin.natAdd n)
    (Fin.natAdd k)
  rw [e₁] at h₁
  -- the tensor that remains still restricts to `T`
  set Y := Tensor.mapFirst P X with hY
  have hY₁ : ∀ i j o, Y (Fin.castAdd 1 i) (Fin.castAdd n' j) (Fin.castAdd k' o) = T i j o := by
    intro i j o
    simp [hY, hX, Tensor.mapFirst, Tensor.reindex, Fin.sum_univ_add, hP,
      cast_assoc_castAdd_castAdd, cast_assoc_natAdd, directSum_apply_natAdd_castAdd_castAdd']
  have hY₂ : ∀ i j o, Y (Fin.castAdd 1 i) (Fin.natAdd n j) (Fin.castAdd k' o) = 0 := by
    intro i j o
    simp [hY, hX, Tensor.mapFirst, Tensor.reindex, directSum_apply_natAdd_castAdd']
  have hY₃ : ∀ j o, Y (Fin.natAdd m 0) (Fin.natAdd n j) (Fin.natAdd k o) =
      T'' (Fin.castAdd q 0) j o +
        ∑ l, P (Fin.natAdd m 0) (Fin.natAdd (m + 1) l) * T'' (Fin.natAdd 1 l) j o := by
    intro j o
    simp [hY, hX, Tensor.mapFirst, Tensor.reindex, Fin.sum_univ_add, hP,
      cast_assoc_castAdd_natAdd, cast_assoc_natAdd]
  -- the remaining slice of `T''` has rank at least two
  have h₂ : 2 ≤ (Y.reindex (Fin.natAdd m) (Fin.natAdd n) (Fin.natAdd k)).flatSecond.rank := by
    by_contra hlt
    push Not at hlt
    obtain ⟨b, Qm, hQ⟩ := exists_eq_mul_of_rank_le_one _ (Nat.lt_succ_iff.mp hlt)
    refine hgood (fun l => P (Fin.natAdd m 0) (Fin.natAdd (m + 1) l)) b (fun o => Qm (o, 0))
      fun j o => ?_
    have e := hQ j (o, 0)
    simp only [Tensor.flatSecond, Tensor.flatFirst, Tensor.cycle, Tensor.reindex] at e
    rw [hY₃] at e
    exact e
  have h₃ := tensorRank_add_rank_flatSecond_le_of_vanish T Y hY₁ hY₂
  omega

/-- Let `T'` be a tensor, and let `E` be a finite family of matrices of rank at most one,
flattened to vectors indexed by pairs of indices. If every first-mode slice of `T'` lies in the
span of `E`, then the rank of `T'` is at most the number of members of `E`. -/
theorem tensorRank_le_of_flatFirst_mem_span {T' : Tensor m' n' k' F} {ι : Type*} [Fintype ι]
    (E : ι → (Fin n' × Fin k' → F))
    (hE : ∀ t, ∃ (u : Vec n' F) (v : Vec k' F), ∀ j o, E t (j, o) = u j * v o)
    (hrow : ∀ i, T'.flatFirst i ∈ Submodule.span F (Set.range E)) :
    tensorRank T' ≤ Fintype.card ι := by
  classical
  choose u v huv using hE
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun F).mp (hrow i)
  have hT : T' = ∑ t ∈ (Finset.univ : Finset ι), Tensor.pure (fun i => c i t) (u t) (v t) := by
    funext i j o
    have e := congrFun (hc i) (j, o)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, huv] at e
    simp only [Finset.sum_apply, Tensor.pure]
    have e' : T' i j o = T'.flatFirst i (j, o) := rfl
    rw [e', ← e]
    exact Finset.sum_congr rfl fun t _ => by ring
  have hd := hasDecomposition_of_finsetSum Finset.univ _ _ _ hT
  rw [Finset.card_univ] at hd
  exact tensorRank_le_iff.mpr hd

/-- The choice of slices to substitute. Let `T'` be a tensor whose first flattening has rank
`q + 1` and whose rank is at least `q + 2`. Then some linear map `V` on the first mode, onto a
space of dimension `1 + q`, makes the last `q` first-mode slices of `V T'` linearly independent,
while no combination of the slices of `V T'` in which the first slice has coefficient one is a
matrix of rank at most one. -/
theorem exists_mapFirst_slices (T' : Tensor m' n' k' F) {q : ℕ}
    (ha : T'.flatFirst.rank = q + 1) (hR : q + 2 ≤ tensorRank T') :
    ∃ V : Matrix (Fin (1 + q)) (Fin m') F,
      q ≤ ((Tensor.mapFirst V T').reindex (Fin.natAdd 1) id id).flatFirst.rank ∧
      ∀ (c : Vec q F) (u : Vec n' F) (v : Vec k' F),
        (∀ j o, Tensor.mapFirst V T' (Fin.castAdd q 0) j o +
          ∑ l, c l * Tensor.mapFirst V T' (Fin.natAdd 1 l) j o = u j * v o) → False := by
  classical
  set S : Submodule F (Fin n' × Fin k' → F) := Submodule.span F (Set.range T'.flatFirst.row)
    with hS
  have hSrank : Module.finrank F S = q + 1 := by
    rw [hS, ← Matrix.rank_eq_finrank_span_row, ha]
  -- the matrices of rank at most one in `S`, and their span `S₁`
  set Z : Set (Fin n' × Fin k' → F) :=
    {x | x ∈ S ∧ ∃ (u : Vec n' F) (v : Vec k' F), ∀ j o, x (j, o) = u j * v o} with hZ
  set S₁ := Submodule.span F Z with hS₁
  have hS₁S : S₁ ≤ S := Submodule.span_le.mpr fun x hx => hx.1
  -- `S₁` is a proper subspace of `S`, since otherwise the rank of `T'` is at most `q + 1`
  obtain ⟨s₀, hs₀S, hs₀⟩ : ∃ s₀ ∈ S, s₀ ∉ S₁ := by
    by_contra! H
    obtain ⟨b, hbZ, hbspan, hbli⟩ := exists_linearIndependent F Z
    have : Finite b := hbli.finite_of_isNoetherian
    let _ := Fintype.ofFinite b
    have hrange : Set.range (fun t : b => (t : Fin n' × Fin k' → F)) = b :=
      Subtype.range_coe_subtype
    have hcard : Fintype.card b ≤ q + 1 := by
      have h₁ := linearIndependent_iff_card_eq_finrank_span.mp hbli
      rw [hrange, Set.finrank, hbspan] at h₁
      exact h₁.trans_le ((Submodule.finrank_mono hS₁S).trans_eq hSrank)
    have hle := tensorRank_le_of_flatFirst_mem_span (T' := T')
      (fun t : b => (t : Fin n' × Fin k' → F)) (fun t => (hbZ t.2).2) fun i => by
        rw [hrange, hbspan]
        exact H _ (Submodule.subset_span ⟨i, rfl⟩)
    omega
  -- a linear form vanishing on `S₁` but not at `s₀`, and the hyperplane it cuts from `S`
  obtain ⟨f, hfs₀, hfS₁⟩ := Submodule.exists_le_ker_of_notMem hs₀
  set g := f ∘ₗ S.subtype with hg
  have hgsurj : LinearMap.range g = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    refine ⟨(c / f s₀) • ⟨s₀, hs₀S⟩, ?_⟩
    simp [hg, div_mul_cancel₀ _ hfs₀]
  have hK : Module.finrank F (LinearMap.ker g) = q := by
    have h₁ := LinearMap.finrank_range_add_finrank_ker g
    rw [hgsurj, finrank_top, Module.finrank_self, hSrank] at h₁
    omega
  -- the hyperplane, as a subspace of the ambient space
  set H := (LinearMap.ker g).map S.subtype with hH
  have hHq : Module.finrank F H = q := by
    rw [hH, Submodule.finrank_map_subtype_eq, hK]
  let bH := Module.finBasisOfFinrankEq F H hHq
  have hbH : ∀ l, (bH l : Fin n' × Fin k' → F) ∈ S ∧ f (bH l) = 0 := by
    intro l
    obtain ⟨y, hy, hyl⟩ := Submodule.mem_map.mp (bH l).2
    rw [← hyl]
    exact ⟨y.2, LinearMap.mem_ker.mp hy⟩
  -- the new slices: `s₀` first, then the basis of the hyperplane
  let σ : Fin (1 + q) → (Fin n' × Fin k' → F) :=
    Fin.append (fun _ => s₀) (fun l => (bH l : Fin n' × Fin k' → F))
  have hσS : ∀ x, σ x ∈ S := by
    intro x
    induction x using Fin.addCases with
    | left x => simpa [σ] using hs₀S
    | right l => simpa [σ] using (hbH l).1
  choose V hV using fun x => (Submodule.mem_span_range_iff_exists_fun F).mp (hσS x)
  have hVT : ∀ x j o, Tensor.mapFirst V T' x j o = σ x (j, o) := by
    intro x j o
    rw [← hV x]
    simp [Tensor.mapFirst, Finset.sum_apply, Matrix.row, Tensor.flatFirst]
  refine ⟨V, ?_, ?_⟩
  · have hli : LinearIndependent F (fun l => (bH l : Fin n' × Fin k' → F)) :=
      bH.linearIndependent.map' H.subtype (Submodule.ker_subtype _)
    have e : ((Tensor.mapFirst V T').reindex (Fin.natAdd 1) id id).flatFirst.row =
        fun l => (bH l : Fin n' × Fin k' → F) := by
      funext l jo
      simp [Matrix.row, Tensor.flatFirst, Tensor.reindex, hVT, σ]
    rw [← e] at hli
    rw [hli.rank_matrix, Fintype.card_fin]
  · intro c u v huv
    set x := s₀ + ∑ l, c l • (bH l : Fin n' × Fin k' → F) with hx
    have hxS : x ∈ S :=
      S.add_mem hs₀S (S.sum_mem fun l _ => S.smul_mem _ (hbH l).1)
    have hxZ : x ∈ Z := by
      refine ⟨hxS, u, v, fun j o => ?_⟩
      have e := huv j o
      simp only [hVT, σ, Fin.append_left, Fin.append_right] at e
      simpa [hx, Finset.sum_apply] using e
    have hfx : f x = 0 := hfS₁ (Submodule.subset_span hxZ)
    simp [hx, map_add, map_sum, map_smul, fun l => (hbH l).2] at hfx
    exact hfs₀ hfx

/-! The flattening bound plus one. -/

/-- Let `T'` be a tensor whose rank exceeds the rank `ρ` of its first flattening. Then the rank
of `T ⊕ T'` is at least the rank of `T` plus `ρ + 1`, for every tensor `T` over every field. -/
theorem tensorRank_add_le_directSum_of_rank_flatFirst_lt (T : Tensor m n k F)
    {T' : Tensor m' n' k' F} (h : T'.flatFirst.rank < tensorRank T') :
    tensorRank T + (T'.flatFirst.rank + 1) ≤ tensorRank (T.directSum T') := by
  have hne : T' ≠ 0 := by
    rintro rfl
    simp at h
  have h₁ := one_le_rank_flatFirst hne
  obtain ⟨q, hq⟩ : ∃ q, T'.flatFirst.rank = q + 1 := ⟨T'.flatFirst.rank - 1, by omega⟩
  obtain ⟨V, hind, hgood⟩ := exists_mapFirst_slices T' hq (by omega)
  have hcore := tensorRank_add_le_directSum_of_slices T (Tensor.mapFirst V T') hind hgood
  have e : T.directSum (Tensor.mapFirst V T') =
      Tensor.mapFirst (directSumMatrix 1 V) (T.directSum T') := by
    rw [mapFirst_directSum, Tensor.mapFirst_one]
  have hle := tensorRank_mapFirst_le (directSumMatrix (1 : Matrix (Fin m) (Fin m) F) V)
    (T.directSum T')
  rw [← e] at hle
  omega

/-- Let `T'` be a tensor whose rank exceeds the rank `ρ` of its second flattening. Then the rank
of `T ⊕ T'` is at least the rank of `T` plus `ρ + 1`, for every tensor `T` over every field. -/
theorem tensorRank_add_le_directSum_of_rank_flatSecond_lt (T : Tensor m n k F)
    {T' : Tensor m' n' k' F} (h : T'.flatSecond.rank < tensorRank T') :
    tensorRank T + (T'.flatSecond.rank + 1) ≤ tensorRank (T.directSum T') := by
  have hc := tensorRank_add_le_directSum_of_rank_flatFirst_lt T.cycle (T' := T'.cycle)
    (by rw [tensorRank_cycle]; exact h)
  rwa [tensorRank_cycle, ← Tensor.directSum_cycle, tensorRank_cycle] at hc

/-- Let `T'` be a tensor whose rank exceeds the rank `ρ` of its third flattening. Then the rank
of `T ⊕ T'` is at least the rank of `T` plus `ρ + 1`, for every tensor `T` over every field. -/
theorem tensorRank_add_le_directSum_of_rank_flatThird_lt (T : Tensor m n k F)
    {T' : Tensor m' n' k' F} (h : T'.flatThird.rank < tensorRank T') :
    tensorRank T + (T'.flatThird.rank + 1) ≤ tensorRank (T.directSum T') := by
  have hc := tensorRank_add_le_directSum_of_rank_flatFirst_lt T.cycle.cycle
    (T' := T'.cycle.cycle) (by rw [tensorRank_cycle, tensorRank_cycle]; exact h)
  rwa [tensorRank_cycle, tensorRank_cycle, ← Tensor.directSum_cycle, ← Tensor.directSum_cycle,
    tensorRank_cycle, tensorRank_cycle] at hc

/-- Let `T'` be a tensor whose rank is at most the rank of one of its three flattenings plus one.
Then the rank of `T ⊕ T'` is the rank of `T` plus the rank of `T'`, for every tensor `T` over every
field. -/
theorem tensorRank_directSum_of_tensorRank_le_rank_flat_add_one (T : Tensor m n k F)
    {T' : Tensor m' n' k' F}
    (h : tensorRank T' ≤ T'.flatFirst.rank + 1 ∨ tensorRank T' ≤ T'.flatSecond.rank + 1 ∨
      tensorRank T' ≤ T'.flatThird.rank + 1) :
    tensorRank (T.directSum T') = tensorRank T + tensorRank T' := by
  apply le_antisymm (tensorRank_directSum_le T T')
  have k₁ := tensorRank_add_rank_flatFirst_le T T'
  have k₂ := tensorRank_add_rank_flatSecond_le T T'
  have k₃ := tensorRank_add_rank_flatThird_le T T'
  rcases h with h | h | h
  · rcases Nat.lt_or_ge T'.flatFirst.rank (tensorRank T') with hlt | hge
    · have := tensorRank_add_le_directSum_of_rank_flatFirst_lt T hlt
      omega
    · omega
  · rcases Nat.lt_or_ge T'.flatSecond.rank (tensorRank T') with hlt | hge
    · have := tensorRank_add_le_directSum_of_rank_flatSecond_lt T hlt
      omega
    · omega
  · rcases Nat.lt_or_ge T'.flatThird.rank (tensorRank T') with hlt | hge
    · have := tensorRank_add_le_directSum_of_rank_flatThird_lt T hlt
      omega
    · omega

/-! Tensors of format `2 × 2 × 2`. -/

/-- A `2 × 2` matrix with determinant zero is an outer product `u vᵀ`. -/
private theorem exists_outer_of_det_eq_zero (M : Matrix (Fin 2) (Fin 2) F) (h : M.det = 0) :
    ∃ (u v : Vec 2 F), ∀ j o, M j o = u j * v o := by
  rw [Matrix.det_fin_two] at h
  by_cases h00 : M 0 0 = 0
  · by_cases h01 : M 0 1 = 0
    · refine ⟨![0, 1], ![M 1 0, M 1 1], fun j o => ?_⟩
      fin_cases j <;> fin_cases o <;> simp [h00, h01]
    · have h10 : M 1 0 = 0 := by
        have h' : M 0 1 * M 1 0 = 0 := by
          rw [h00] at h
          linear_combination -h
        rcases mul_eq_zero.mp h' with h' | h'
        · exact absurd h' h01
        · exact h'
      refine ⟨![M 0 1, M 1 1], ![0, 1], fun j o => ?_⟩
      fin_cases j <;> fin_cases o <;> simp [h00, h10]
  · refine ⟨![1, M 1 0 / M 0 0], ![M 0 0, M 0 1], fun j o => ?_⟩
    fin_cases j <;> fin_cases o
    · simp
    · simp
    · simp [h00]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp
      linear_combination h

/-- Every tensor of format `2 × 2 × 2` has rank at most three, over every field. -/
theorem tensorRank_le_three_of_two_two_two (X : Tensor 2 2 2 F) : tensorRank X ≤ 3 := by
  classical
  let M : Vec 2 F → Matrix (Fin 2) (Fin 2) F := fun β j o => β 0 * X 0 j o + β 1 * X 1 j o
  by_cases hcase : ∃ β : Vec 2 F, β ≠ 0 ∧ (M β).det = 0
  · -- a singular combination: a pure tensor plus a pencil of rank two
    obtain ⟨β, hβ, hdet⟩ := hcase
    obtain ⟨u, v, huv⟩ := exists_outer_of_det_eq_zero (M β) hdet
    obtain ⟨w, hw⟩ : ∃ w : Vec 2 F, β 0 * w 0 + β 1 * w 1 = 1 := by
      by_cases h0 : β 0 = 0
      · have h1 : β 1 ≠ 0 := by
          intro h1
          apply hβ
          funext i
          fin_cases i <;> simp [h0, h1]
        exact ⟨![0, (β 1)⁻¹], by simp [h0, h1]⟩
      · exact ⟨![(β 0)⁻¹, 0], by simp [h0]⟩
    let N : Matrix (Fin 2) (Fin 2) F := fun j o => w 1 * X 0 j o - w 0 * X 1 j o
    have hX₁ : ∀ i j o, X i j o = w i * (u j * v o) + (![β 1, -β 0] : Vec 2 F) i * N j o := by
      intro i j o
      have e := huv j o
      simp only [M] at e
      fin_cases i
      · simp only [N, Fin.zero_eta, Matrix.cons_val_zero]
        linear_combination w 0 * e - X 0 j o * hw
      · simp only [N, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        linear_combination w 1 * e - X 1 j o * hw
    have hX : X = Tensor.pure w u v + (Tensor.pure ![β 1, -β 0] ![1, 0] (N 0) +
        Tensor.pure ![β 1, -β 0] ![0, 1] (N 1)) := by
      funext i j o
      simp only [Pi.add_apply, Tensor.pure]
      rw [hX₁ i j o]
      fin_cases j <;> simp <;> ring
    rw [hX]
    refine (tensorRank_add_le _ _).trans ?_
    have h₁ := tensorRank_pure_le_one w u v
    have h₂ := (tensorRank_add_le (Tensor.pure ![β 1, -β 0] ![1, 0] (N 0))
      (Tensor.pure ![β 1, -β 0] ![0, 1] (N 1)))
    have h₃ := tensorRank_pure_le_one (![β 1, -β 0] : Vec 2 F) ![1, 0] (N 0)
    have h₄ := tensorRank_pure_le_one (![β 1, -β 0] : Vec 2 F) ![0, 1] (N 1)
    omega
  · -- every nonzero combination is invertible: the first slice is invertible
    push Not at hcase
    let A : Matrix (Fin 2) (Fin 2) F := fun j o => X 0 j o
    let B : Matrix (Fin 2) (Fin 2) F := fun j o => X 1 j o
    have hA : A.det ≠ 0 := by
      have h10 : (![1, 0] : Vec 2 F) ≠ 0 := by
        intro h
        have := congrFun h 0
        simp at this
      have e : M ![1, 0] = A := by
        ext j o
        simp [M, A]
      rw [← e]
      exact hcase _ h10
    set C := A⁻¹ * B with hC
    have hAC : A * C = B := Matrix.mul_nonsing_inv_cancel_left A B (isUnit_iff_ne_zero.mpr hA)
    have hr : C 1 0 ≠ 0 := by
      intro hr
      have hβ : (![-(C 0 0), 1] : Vec 2 F) ≠ 0 := by
        intro h
        have := congrFun h 1
        simp at this
      apply hcase _ hβ
      have e : M ![-(C 0 0), 1] = A * (C - C 0 0 • (1 : Matrix (Fin 2) (Fin 2) F)) := by
        rw [Matrix.mul_sub, hAC, Matrix.mul_smul, Matrix.mul_one]
        ext j o
        rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        simp only [M, A, B, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [e, Matrix.det_mul, Matrix.det_fin_two (C - _)]
      simp [hr]
    -- `X` is the image of the tensor with slices `1` and `C`
    let Y : Tensor 2 2 2 F := fun i j o =>
      if i = 0 then (1 : Matrix (Fin 2) (Fin 2) F) j o else C j o
    have hXY : X = Tensor.mapSecond A Y := by
      funext i j o
      fin_cases i
      · simp [Tensor.mapSecond, Y, Matrix.one_apply, A]
      · have e := congrFun (congrFun hAC j) o
        simp only [Matrix.mul_apply, B] at e
        simp [Tensor.mapSecond, Y, e]
    have hY : tensorRank Y ≤ 3 := by
      refine tensorRank_le (r := 3)
        ⟨![![1, -(C 0 1 * C 1 0 - C 0 0 * C 1 1)], ![1, C 0 0 + C 1 1 - 1], ![0, 1]],
          ![![1, 0], ![C 0 0, C 1 0], ![C 0 1 * C 1 0 - C 0 0 * C 1 1 + C 0 0, C 1 0]],
          ![![1, -C 0 0 / C 1 0], ![0, 1 / C 1 0], ![1, (1 - C 0 0) / C 1 0]], ?_⟩
      intro i j o
      fin_cases i <;> fin_cases j <;> fin_cases o <;>
        simp [Y, Fin.sum_univ_three, Matrix.one_apply] <;> field_simp <;> ring
    have hle : tensorRank (Tensor.mapSecond A Y) ≤ tensorRank Y := by
      have h := tensorRank_transform_le Y (1 : Matrix (Fin 2) (Fin 2) F) A
        (1 : Matrix (Fin 2) (Fin 2) F)
      rwa [Tensor.transform, Tensor.mapThird_one, Tensor.mapFirst_one] at h
    rw [hXY]
    omega

/-- A tensor of format `a × b × c` with `a`, `b`, `c` at most two has rank at most three. -/
private theorem tensorRank_le_three_of_le_two {a b c : ℕ} (ha : a ≤ 2) (hb : b ≤ 2)
    (hc : c ≤ 2) (Y : Tensor a b c F) : tensorRank Y ≤ 3 := by
  rcases Nat.lt_or_ge a 2 with ha' | ha'
  · have h := tensorRank_le_mul_left Y
    have := Nat.mul_le_mul (show a ≤ 1 by omega) hb
    omega
  rcases Nat.lt_or_ge b 2 with hb' | hb'
  · have h := tensorRank_le_mul_right Y
    have := Nat.mul_le_mul (show b ≤ 1 by omega) hc
    omega
  rcases Nat.lt_or_ge c 2 with hc' | hc'
  · have h := tensorRank_le_mul_outer Y
    have := Nat.mul_le_mul (show c ≤ 1 by omega) ha
    omega
  obtain rfl : a = 2 := by omega
  obtain rfl : b = 2 := by omega
  obtain rfl : c = 2 := by omega
  exact tensorRank_le_three_of_two_two_two Y

/-- Let `T'` be a tensor whose three flattenings have rank at most two. Then the rank of `T'` is
at most three, over every field. -/
theorem tensorRank_le_three_of_rank_flat_le_two {T' : Tensor m' n' k' F}
    (h₁ : T'.flatFirst.rank ≤ 2) (h₂ : T'.flatSecond.rank ≤ 2) (h₃ : T'.flatThird.rank ≤ 2) :
    tensorRank T' ≤ 3 := by
  obtain ⟨T₁, U₁, V₁, hU₁, hV₁⟩ := exists_compress_first T' rfl
  obtain ⟨T₂, U₂, V₂, hU₂, hV₂⟩ := exists_compress_first T'.cycle rfl
  obtain ⟨T₃, U₃, V₃, hU₃, hV₃⟩ := exists_compress_first T'.cycle.cycle rfl
  have e₁ : Tensor.mapFirst (U₁ * V₁) T' = T' := by
    rw [← Tensor.mapFirst_mapFirst, hV₁, hU₁]
  have e₂ : Tensor.mapSecond (U₂ * V₂) T' = T' := by
    have e : Tensor.mapFirst (U₂ * V₂) T'.cycle = T'.cycle := by
      rw [← Tensor.mapFirst_mapFirst, hV₂, hU₂]
    calc Tensor.mapSecond (U₂ * V₂) T' = (Tensor.mapFirst (U₂ * V₂) T'.cycle).cycle.cycle := rfl
      _ = T' := by rw [e]; rfl
  have e₃ : Tensor.mapThird (U₃ * V₃) T' = T' := by
    have e : Tensor.mapFirst (U₃ * V₃) T'.cycle.cycle = T'.cycle.cycle := by
      rw [← Tensor.mapFirst_mapFirst, hV₃, hU₃]
    calc Tensor.mapThird (U₃ * V₃) T' = (Tensor.mapFirst (U₃ * V₃) T'.cycle.cycle).cycle := rfl
      _ = T' := by rw [e]; rfl
  have hT : T' = (T'.transform V₁ V₂ V₃).transform U₁ U₂ U₃ := by
    rw [Tensor.transform_transform]
    simp only [Tensor.transform, e₃, e₂, e₁]
  rw [hT]
  exact (tensorRank_transform_le _ _ _ _).trans (tensorRank_le_three_of_le_two h₁ h₂ h₃ _)

/-! Summands of rank four. -/

/-- Let `T'` be a tensor of rank at most four. Then the rank of `T ⊕ T'` is the rank of `T` plus
the rank of `T'`, for every tensor `T` over every field. -/
theorem tensorRank_directSum_of_tensorRank_le_four (T : Tensor m n k F)
    {T' : Tensor m' n' k' F} (h : tensorRank T' ≤ 4) :
    tensorRank (T.directSum T') = tensorRank T + tensorRank T' := by
  rcases Nat.lt_or_ge (tensorRank T') 4 with hlt | hge
  · exact tensorRank_directSum_of_tensorRank_le_three T (by omega)
  apply tensorRank_directSum_of_tensorRank_le_rank_flat_add_one T
  by_contra hcon
  push Not at hcon
  obtain ⟨c₁, c₂, c₃⟩ := hcon
  have := tensorRank_le_three_of_rank_flat_le_two (T' := T') (by omega) (by omega) (by omega)
  omega

/-- Let `T` be a tensor of rank at most four. Then the rank of `T ⊕ T'` is the rank of `T` plus
the rank of `T'`, for every tensor `T'` over every field. -/
theorem tensorRank_directSum_of_tensorRank_le_four_left {T : Tensor m n k F}
    (T' : Tensor m' n' k' F) (h : tensorRank T ≤ 4) :
    tensorRank (T.directSum T') = tensorRank T + tensorRank T' := by
  rw [← tensorRank_directSum_comm, tensorRank_directSum_of_tensorRank_le_four T' h, add_comm]

/-- Additivity holds over every field whenever one of the two summands has rank at most four.
If the smaller of the ranks of `T` and `T'` is at most four, then the rank of `T ⊕ T'` is the
rank of `T` plus the rank of `T'`. -/
theorem tensorRank_directSum_of_min_le_four (T : Tensor m n k F) (T' : Tensor m' n' k' F)
    (h : min (tensorRank T) (tensorRank T') ≤ 4) :
    tensorRank (T.directSum T') = tensorRank T + tensorRank T' := by
  rcases le_total (tensorRank T) (tensorRank T') with hle | hle
  · exact tensorRank_directSum_of_tensorRank_le_four_left T' (by omega)
  · exact tensorRank_directSum_of_tensorRank_le_four T (by omega)

end Field

end OpenTanuki
