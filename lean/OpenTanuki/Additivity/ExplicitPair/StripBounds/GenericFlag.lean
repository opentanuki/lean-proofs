import OpenTanuki.Additivity.ExplicitPair.StripBounds.PairSpan
import OpenTanuki.Algebra.JacobianCriterion
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Strip bounds: generic coordinate flags

The strip comparisons retain the first coordinates of each factor after a fixed change of
basis, a *coordinate flag*. For the closure of the pair tables, the true pair ranks have to be
nondecreasing and concave in the retained widths. Monotonicity holds for every flag, and
concavity holds for generic flags.

Let `x_i` be families of vectors in `L^{n_i}`, one family for each mode `i` of a finite set, and
let `k ⊆ L` be an infinite subfield. Then there are invertible matrices `G_i` over `k` with the
following property (`exists_generic_flags`). For every two distinct modes `i ≠ j` and every two
sets `I` and `J` of coordinates, the pair rank of the vectors `G_i x_{ih}` and `G_j x_{jh}`, with
the coordinates outside `I` and `J` replaced by zero, equals the pair rank with the first `|I|`
and `|J|` coordinates retained.

For each choice of `I` and `J`, a nonzero minor of the matrix of coordinates witnesses the
largest pair rank over all matrices `G_i` with entries in `L`. This minor is a nonzero
polynomial in the entries of the `G_i`. Finitely many nonzero polynomials have a common
nonvanishing point with coordinates in `k`, because `k` is infinite (`exists_eval_ne_zero`), and
at that point every pair rank attains its largest value. A permutation of the coordinates moves
an initial segment onto any set of the same size and does not change the largest values, so
these depend only on `|I|` and `|J|`.

With such flags the pair ranks of initial segments are nondecreasing and concave in both widths,
so the closure of every table of lower bounds stays below them
(`closeTable_le_pairRank_initial`). Since the `G_i` have entries in `k`, a flag over `ℚ` does not
raise the budget of a pair test.
-/

namespace OpenTanuki.Additivity.ExplicitPair.StripBound

open Matrix Module OpenTanuki.Additivity.ExplicitPair.ProfileCheck

variable {L : Type*} [Field L]

/-- Finitely many nonzero polynomials over `L` have a common point with coordinates in an
infinite subfield `k` at which none of them vanishes. -/
theorem exists_eval_ne_zero {k : Type*} [Field k] [Infinite k] [Algebra k L] {σ ι : Type*}
    (s : Finset ι) (p : ι → MvPolynomial σ L) (hp : ∀ i ∈ s, p i ≠ 0) :
    ∃ z : σ → k, ∀ i ∈ s, MvPolynomial.eval (fun c => algebraMap k L (z c)) (p i) ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have hP : ∏ i ∈ s, p i ≠ 0 := Finset.prod_ne_zero_iff.mpr hp
  apply hP
  refine MvPolynomial.funext_set (fun _ => Set.range (algebraMap k L))
    (fun _ => Set.infinite_range_of_injective (algebraMap k L).injective) fun x hx => ?_
  have : ∀ c, ∃ y, algebraMap k L y = x c := fun c => hx c (Set.mem_univ _)
  choose z hz using this
  obtain ⟨i, hi, h0⟩ := hcon z
  have hxz : (fun c => algebraMap k L (z c)) = x := funext hz
  rw [hxz] at h0
  rw [map_prod, map_zero]
  exact Finset.prod_eq_zero hi h0

/-- A nonzero `M × M` minor shows that the rank is at least `M`. -/
theorem le_rank_of_det_submatrix_ne_zero {m n : Type*} [Fintype m] [Fintype n] {M : ℕ}
    (A : Matrix m n L) (r : Fin M → m) (c : Fin M → n) (h : (A.submatrix r c).det ≠ 0) :
    M ≤ A.rank := by
  classical
  have := A.rank_submatrix_le r c
  rwa [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)),
    Fintype.card_fin] at this

/-- The pair rank is the rank of the matrix of coordinates of the products. -/
theorem pairRank_eq_rank {q a b : ℕ} (v : Fin q → Fin a → L) (w : Fin q → Fin b → L) :
    pairRank v w = (Matrix.of fun (h : Fin q) (c : Fin a × Fin b) => v h c.1 * w h c.2).rank := by
  rw [Matrix.rank_eq_finrank_span_row, pairRank, pairSpan]
  let e : Matrix (Fin a) (Fin b) L ≃ₗ[L] (Fin a × Fin b → L) :=
    (LinearEquiv.curry L L (Fin a) (Fin b)).symm
  rw [← e.finrank_map_eq, Submodule.map_span, ← Set.range_comp]
  rfl

/-- Permuting the coordinates of the first factor keeps the pair rank. -/
theorem pairRank_comp_left {q a b : ℕ} (v : Fin q → Fin a → L) (w : Fin q → Fin b → L)
    (e : Fin a ≃ Fin a) : pairRank (fun h => v h ∘ e) w = pairRank v w := by
  have key : ∀ (e : Fin a ≃ Fin a) (v : Fin q → Fin a → L),
      pairRank (fun h => v h ∘ e) w ≤ pairRank v w := by
    intro e v
    have := pairRank_mulVec_le ((1 : Matrix (Fin a) (Fin a) L).submatrix e id)
      (1 : Matrix (Fin b) (Fin b) L) v w
    have h1 : ∀ h, (1 : Matrix (Fin a) (Fin a) L).submatrix e id *ᵥ v h = v h ∘ e := by
      intro h
      funext i
      simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
    simp only [h1, Matrix.one_mulVec] at this
    exact this
  refine le_antisymm (key e v) ?_
  have := key e.symm (fun h => v h ∘ e)
  simpa [Function.comp_assoc] using this

/-- The pair rank is symmetric in the two factors. -/
theorem pairRank_comm {q a b : ℕ} (v : Fin q → Fin a → L) (w : Fin q → Fin b → L) :
    pairRank v w = pairRank w v := by
  have hS : (Submodule.span L (Set.range fun h => vecMulVec (v h) (w h))).map
      (Matrix.transposeLinearEquiv (Fin a) (Fin b) L L).toLinearMap =
        Submodule.span L (Set.range fun h => vecMulVec (w h) (v h)) := by
    rw [Submodule.map_span]
    congr 1
    ext M
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, LinearEquiv.coe_coe,
      Matrix.transposeLinearEquiv_apply]
    exact exists_congr fun h => by rw [show (transposeAddEquiv (Fin a) (Fin b) L).toFun
      (vecMulVec (v h) (w h)) = (vecMulVec (v h) (w h))ᵀ from rfl, Matrix.transpose_vecMulVec]
  rw [pairRank, pairRank, pairSpan, pairSpan, ← hS, LinearEquiv.finrank_map_eq]

/-- Permuting the coordinates of the second factor keeps the pair rank. -/
theorem pairRank_comp_right {q a b : ℕ} (v : Fin q → Fin a → L) (w : Fin q → Fin b → L)
    (e : Fin b ≃ Fin b) : pairRank v (fun h => w h ∘ e) = pairRank v w := by
  rw [pairRank_comm, pairRank_comp_left, pairRank_comm]


/-- The first `d` coordinates of `Fin m` are `d` coordinates, for `d ≤ m`. -/
theorem card_initial {m d : ℕ} (hd : d ≤ m) : (initial m d).card = d := by
  have : initial m d = Finset.univ.map (Fin.castLEEmb hd) := by
    ext a
    simp only [initial, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply]
    constructor
    · intro ha
      exact ⟨⟨a, ha⟩, Fin.ext rfl⟩
    · rintro ⟨b, rfl⟩
      exact b.2
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- A permutation of the coordinates that moves an initial segment onto a given set of the same
size. -/
theorem exists_equiv_initial {m : ℕ} (I : Finset (Fin m)) :
    ∃ e : Fin m ≃ Fin m, ∀ a, a ∈ initial m I.card ↔ e a ∈ I := by
  classical
  have hd : I.card ≤ m := by simpa using Finset.card_le_univ I
  have h1 : Fintype.card {a // a ∈ initial m I.card} = Fintype.card {a // a ∈ I} := by
    rw [Fintype.card_coe, Fintype.card_coe, card_initial hd]
  have h2 : Fintype.card {a // a ∉ initial m I.card} = Fintype.card {a // a ∉ I} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe,
      Fintype.card_coe, card_initial hd]
  refine ⟨Equiv.subtypeCongr (Fintype.equivOfCardEq h1) (Fintype.equivOfCardEq h2), fun a => ?_⟩
  by_cases ha : a ∈ initial m I.card
  · simp only [ha, true_iff]
    simp [Equiv.subtypeCongr, ha]
  · simp only [ha, false_iff]
    have := ((Fintype.equivOfCardEq h2) ⟨a, ha⟩).2
    simpa [Equiv.subtypeCongr, ha] using this

/-- The flagged vectors `G_i x_{ih}`, for matrices `G_i` over a subfield `k` of `L`. -/
def flagged {k : Type*} [Field k] [Algebra k L] {ι : Type*} {n : ι → ℕ} {q : ℕ}
    (G : (i : ι) → Matrix (Fin (n i)) (Fin (n i)) k) (x : (i : ι) → Fin q → Fin (n i) → L)
    (i : ι) (h : Fin q) : Fin (n i) → L :=
  (G i).map (algebraMap k L) *ᵥ x i h

/-- Generic coordinate flags exist. Let `x_i` be families of vectors in `L^{n_i}`, one for each
mode `i` of a finite set, and let `k ⊆ L` be an infinite subfield. Then there are invertible
matrices `G_i` over `k` such that, for every two distinct modes `i ≠ j` and all sets `I` and `J`
of coordinates, the pair rank of the vectors `G_i x_{ih}` and `G_j x_{jh}` with the coordinates
outside `I` and `J` replaced by zero equals the pair rank with the first `|I|` and `|J|`
coordinates retained. -/
theorem exists_generic_flags {k : Type*} [Field k] [Infinite k] [Algebra k L] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {q : ℕ} (x : (i : ι) → Fin q → Fin (n i) → L) :
    ∃ G : (i : ι) → Matrix (Fin (n i)) (Fin (n i)) k, (∀ i, (G i).det ≠ 0) ∧
      ∀ i j, i ≠ j → ∀ (I : Finset (Fin (n i))) (J : Finset (Fin (n j))),
        pairRank (fun h => mask I (flagged G x i h)) (fun h => mask J (flagged G x j h)) =
          pairRank (fun h => mask (initial (n i) I.card) (flagged G x i h))
            (fun h => mask (initial (n j) J.card) (flagged G x j h)) := by
  classical
  let R : ((i : ι) → Matrix (Fin (n i)) (Fin (n i)) L) → (i j : ι) → Finset (Fin (n i)) →
      Finset (Fin (n j)) → ℕ := fun G' i j I J =>
    pairRank (fun h => mask I (G' i *ᵥ x i h)) (fun h => mask J (G' j *ᵥ x j h))
  have hRq : ∀ G' i j I J, R G' i j I J ≤ q := fun _ _ _ _ _ => pairRank_le_card _ _
  let vals : (i j : ι) → Finset (Fin (n i)) → Finset (Fin (n j)) → Set ℕ :=
    fun i j I J => Set.range fun G' => R G' i j I J
  have hbdd : ∀ i j I J, BddAbove (vals i j I J) := fun i j I J =>
    ⟨q, by rintro _ ⟨G', rfl⟩; exact hRq G' i j I J⟩
  let Mx : (i j : ι) → Finset (Fin (n i)) → Finset (Fin (n j)) → ℕ :=
    fun i j I J => sSup (vals i j I J)
  have hMx_mem : ∀ i j I J, Mx i j I J ∈ vals i j I J := fun i j I J =>
    Nat.sSup_mem (Set.range_nonempty _) (hbdd i j I J)
  have hle_Mx : ∀ G' i j I J, R G' i j I J ≤ Mx i j I J := fun G' i j I J =>
    le_csSup (hbdd i j I J) ⟨G', rfl⟩
  -- Polynomial matrices in the entries of generic flags.
  let σ := (i : ι) × (Fin (n i) × Fin (n i))
  let gen : (i : ι) → Fin q → Fin (n i) → MvPolynomial σ L := fun i h a =>
    ∑ l, MvPolynomial.X ⟨i, (a, l)⟩ * MvPolynomial.C (x i h l)
  let Cp : (i j : ι) → Finset (Fin (n i)) → Finset (Fin (n j)) →
      Matrix (Fin q) (Fin (n i) × Fin (n j)) (MvPolynomial σ L) := fun i j I J =>
    Matrix.of fun h c => (if c.1 ∈ I then gen i h c.1 else 0) * (if c.2 ∈ J then gen j h c.2 else 0)
  let pt : ((i : ι) → Matrix (Fin (n i)) (Fin (n i)) L) → σ → L := fun G' c => G' c.1 c.2.1 c.2.2
  have hgen : ∀ G' i h a, MvPolynomial.eval (pt G') (gen i h a) = (G' i *ᵥ x i h) a := by
    intro G' i h a
    simp [gen, pt, Matrix.mulVec, dotProduct]
  have hCp : ∀ G' i j I J, ((Cp i j I J).map (MvPolynomial.eval (pt G'))).rank =
      R G' i j I J := by
    intro G' i j I J
    simp only [R]
    rw [pairRank_eq_rank]
    congr 1
    ext h c
    simp only [Cp, Matrix.map_apply, Matrix.of_apply, map_mul, mask, apply_ite
      (MvPolynomial.eval (pt G')), map_zero, hgen]
  have hpoly : ∀ i j I J, ∃ p : MvPolynomial σ L, p ≠ 0 ∧
      ∀ G', MvPolynomial.eval (pt G') p ≠ 0 → Mx i j I J ≤ R G' i j I J := by
    intro i j I J
    obtain ⟨G', hG'⟩ := hMx_mem i j I J
    have hrk : Mx i j I J ≤ ((Cp i j I J).map (MvPolynomial.eval (pt G'))).rank := by
      rw [hCp]
      exact hG'.ge
    obtain ⟨r, c, hdet⟩ := OpenTanuki.exists_submatrix_det_ne_zero_of_le_rank _ hrk
    refine ⟨((Cp i j I J).submatrix r c).det, fun h0 => hdet ?_, fun G'' hG'' => ?_⟩
    · have := congrArg (MvPolynomial.eval (pt G')) h0
      rwa [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map, map_zero] at this
    · rw [← hCp]
      refine le_rank_of_det_submatrix_ne_zero _ r c ?_
      rwa [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map] at hG''
  choose p hp0 hpM using hpoly
  let gdet : (i : ι) → MvPolynomial σ L := fun i =>
    (Matrix.of fun a b => (MvPolynomial.X ⟨i, (a, b)⟩ : MvPolynomial σ L)).det
  have hgdet : ∀ G' i, MvPolynomial.eval (pt G') (gdet i) = (G' i).det := by
    intro G' i
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    congr 1
    ext a b
    simp [pt]
  have hgdet0 : ∀ i, gdet i ≠ 0 := by
    intro i h0
    have := hgdet (fun _ => 1) i
    rw [h0, map_zero, Matrix.det_one] at this
    exact zero_ne_one this
  let κ := ((i : ι) × (j : ι) × Finset (Fin (n i)) × Finset (Fin (n j))) ⊕ ι
  let P : κ → MvPolynomial σ L
    | Sum.inl c => p c.1 c.2.1 c.2.2.1 c.2.2.2
    | Sum.inr i => gdet i
  obtain ⟨z, hz⟩ := exists_eval_ne_zero (k := k) Finset.univ P (by
    rintro (c | i) _
    · exact hp0 _ _ _ _
    · exact hgdet0 i)
  let G : (i : ι) → Matrix (Fin (n i)) (Fin (n i)) k := fun i a b => z ⟨i, (a, b)⟩
  let G' : (i : ι) → Matrix (Fin (n i)) (Fin (n i)) L := fun i => (G i).map (algebraMap k L)
  have hpt : pt G' = fun c => algebraMap k L (z c) := rfl
  have hmax : ∀ i j I J, R G' i j I J = Mx i j I J := fun i j I J =>
    le_antisymm (hle_Mx G' i j I J) (hpM i j I J G' (by
      rw [hpt]
      exact hz (Sum.inl ⟨i, j, I, J⟩) (Finset.mem_univ _)))
  refine ⟨G, fun i => ?_, fun i j hij I J => ?_⟩
  · have := hz (Sum.inr i) (Finset.mem_univ _)
    change MvPolynomial.eval (fun c => algebraMap k L (z c)) (gdet i) ≠ 0 at this
    rw [← hpt, hgdet] at this
    intro h0
    apply this
    change ((G i).map (algebraMap k L)).det = 0
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  · change R G' i j I J = R G' i j (initial (n i) I.card) (initial (n j) J.card)
    rw [hmax, hmax]
    obtain ⟨e, he⟩ := exists_equiv_initial I
    obtain ⟨e', he'⟩ := exists_equiv_initial J
    have hR : ∀ G₁ G₂ : (i : ι) → Matrix (Fin (n i)) (Fin (n i)) L, G₁ i = G₂ i → G₁ j = G₂ j →
        ∀ I J, R G₁ i j I J = R G₂ i j I J := by
      intro G₁ G₂ h1 h2 I J
      simp only [R, h1, h2]
    have hperm : ∀ G₁ G₂ : (i : ι) → Matrix (Fin (n i)) (Fin (n i)) L,
        G₂ i = (G₁ i).submatrix e id → G₂ j = (G₁ j).submatrix e' id →
        R G₁ i j I J = R G₂ i j (initial (n i) I.card) (initial (n j) J.card) := by
      intro G₁ G₂ h1 h2
      simp only [R, h1, h2]
      have hm : ∀ {m : ℕ} (e : Fin m ≃ Fin m) (K : Finset (Fin m)),
          (∀ a, a ∈ initial m K.card ↔ e a ∈ K) → ∀ (M : Matrix (Fin m) (Fin m) L) (y : Fin m → L),
          mask (initial m K.card) (M.submatrix e id *ᵥ y) = mask K (M *ᵥ y) ∘ e := by
        intro m e K hK M y
        funext a
        simp only [mask, Function.comp_apply, hK a]
        split_ifs <;> simp [Matrix.mulVec, dotProduct]
      simp only [hm e I he, hm e' J he', pairRank_comp_left, pairRank_comp_right]
    have hvals : vals i j I J = vals i j (initial (n i) I.card) (initial (n j) J.card) := by
      ext m
      constructor
      · rintro ⟨G₁, rfl⟩
        refine ⟨Function.update (Function.update G₁ i ((G₁ i).submatrix e id)) j
          ((G₁ j).submatrix e' id), (hperm G₁ _ ?_ ?_).symm⟩
        · rw [Function.update_of_ne hij, Function.update_self]
        · rw [Function.update_self]
      · rintro ⟨G₂, rfl⟩
        let G₁ := Function.update (Function.update G₂ i ((G₂ i).submatrix e.symm id)) j
          ((G₂ j).submatrix e'.symm id)
        have h1 : G₁ i = (G₂ i).submatrix e.symm id := by
          simp only [G₁]
          rw [Function.update_of_ne hij, Function.update_self]
        have h2 : G₁ j = (G₂ j).submatrix e'.symm id := by
          simp only [G₁]
          rw [Function.update_self]
        refine ⟨G₁, (hperm G₁ G₂ ?_ ?_)⟩
        · rw [h1, Matrix.submatrix_submatrix]
          simp
        · rw [h2, Matrix.submatrix_submatrix]
          simp
    simp only [Mx, hvals]


/-- The closure bound for retained widths. Let `v_h ∈ L^A` and `w_h ∈ L^B` be such that the pair
rank after masking depends only on the sizes of the two retained sets. Let `u(x, y)` be the pair
rank with the first `x` coordinates of `v_h` and the first `y` coordinates of `w_h` retained.
Then `u` is nondecreasing and concave in both widths, and the closure of every table `t ≤ u`
stays below `u`. -/
theorem closeTable_le_pairRank_initial {q A B : ℕ} (v : Fin q → Fin A → L)
    (w : Fin q → Fin B → L)
    (hex : ∀ (I : Finset (Fin A)) (J : Finset (Fin B)),
      pairRank (fun h => mask I (v h)) (fun h => mask J (w h)) =
        pairRank (fun h => mask (initial A I.card) (v h)) (fun h => mask (initial B J.card) (w h)))
    (t : ℕ → ℕ → ℕ)
    (ht : ∀ x < A + 1, ∀ y < B + 1, t x y ≤
      pairRank (fun h => mask (initial A x) (v h)) (fun h => mask (initial B y) (w h))) :
    ∀ x < A + 1, ∀ y < B + 1, closeTable (A + 1) (B + 1) t x y ≤
      pairRank (fun h => mask (initial A x) (v h)) (fun h => mask (initial B y) (w h)) := by
  classical
  have hsub : ∀ {m x y : ℕ}, x ≤ y → initial m x ⊆ initial m y := by
    intro m x y hxy a ha
    simp only [initial, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    omega
  have hins : ∀ {m d : ℕ} (hd : 0 < d) (hdm : d < m),
      (insert (⟨d, hdm⟩ : Fin m) (initial m (d - 1))).card = d := by
    intro m d hd hdm
    rw [Finset.card_insert_of_notMem, card_initial (by omega)]
    · omega
    · simp [initial]
  refine closeTable_le_of_concave ht ?_ ?_ ?_ ?_
  · intro x y hx _
    exact pairRank_mask_mono _ _ (hsub (Nat.le_succ x))
  · intro x y hx0 hx hy
    refine pairRank_initial_concave v _ hx0 (by omega) ?_
    have := hex (insert ⟨x, by omega⟩ (initial A (x - 1))) (initial B y)
    rwa [hins hx0 (by omega), card_initial (by omega)] at this
  · intro x y _ hy
    rw [pairRank_comm, pairRank_comm (fun h => mask (initial A x) (v h))]
    exact pairRank_mask_mono _ _ (hsub (Nat.le_succ y))
  · intro x y hx hy0 hy
    rw [pairRank_comm, pairRank_comm (fun h => mask (initial A x) (v h)) (fun h => mask _ (w h)),
      pairRank_comm (fun h => mask (initial A x) (v h)) (fun h => mask (initial B y) (w h))]
    refine pairRank_initial_concave w _ hy0 (by omega) ?_
    have := hex (initial A x) (insert ⟨y, by omega⟩ (initial B (y - 1)))
    rw [hins hy0 (by omega), card_initial (by omega)] at this
    rw [pairRank_comm, this, pairRank_comm]

end OpenTanuki.Additivity.ExplicitPair.StripBound
