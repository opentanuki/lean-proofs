import OpenTanuki.Additivity.ExplicitPair.StripBounds.ImageBoxes

/-!
# Strip bounds: generic coordinate flags after fixed coordinates

The recurrence of restored images works in coordinates that start with a fixed block. For a mode
`i`, let `Φ_i` be an `f_i × n_i` matrix, for instance a quotient by the image of a map, and let
`G_i` be an `n_i × n_i` matrix. The vector `x ∈ L^{n_i}` gets the coordinates
`(Φ_i x, G_i x) ∈ L^{f_i + n_i}`, and the boxes of the recurrence retain the first `f_i`
coordinates together with some of the coordinates of `G_i x`.

Let `x_i` be families of vectors in `L^{n_i}`, one family for each mode `i` of a finite set, and
let `k ⊆ L` be an infinite subfield. Then there are matrices `G_i` over `k` with two properties
(`exists_relative_flags`).

* For every two distinct modes `i ≠ j` and all sets `I` and `J` of coordinates, the pair rank of
  the vectors `(Φ_i x_{ih}, G_i x_{ih})` and `(Φ_j x_{jh}, G_j x_{jh})`, with the coordinates of
  `G_i x_{ih}` outside `I` and of `G_j x_{jh}` outside `J` replaced by zero, equals the pair rank
  with the first `|I|` and `|J|` coordinates of `G_i x_{ih}` and `G_j x_{jh}` retained.
* For given matrices `M_i` of rank at least `p_i ≤ n_i`, the first `p_i` rows of `G_i` times
  `M_i` have rank at least `p_i`.

The proof is that of `exists_generic_flags`. For each choice of `I` and `J`, a nonzero minor
witnesses the largest pair rank over all matrices `G_i` with entries in `L`, and a nonzero minor
of the product of the first rows with `M_i` witnesses the second property. These are nonzero
polynomials in the entries of the `G_i`, so they have a common nonvanishing point with
coordinates in `k`. A permutation of the coordinates of `G_i x` moves an initial segment onto any
set of the same size and does not change the largest values.
-/

namespace OpenTanuki.Additivity.ExplicitPair.StripBound

open Matrix Module OpenTanuki.Additivity.ExplicitPair.ProfileCheck

variable {L : Type*} [Field L]

/-- The permutation of `Fin (f + n)` that fixes the first `f` coordinates and permutes the last
`n` coordinates by `e`. -/
def appendEquiv (f : ℕ) {n : ℕ} (e : Fin n ≃ Fin n) : Fin (f + n) ≃ Fin (f + n) :=
  (finSumFinEquiv.symm.trans ((Equiv.refl (Fin f)).sumCongr e)).trans finSumFinEquiv

omit [Field L] in
/-- Reindexing `(u, v)` by `appendEquiv f e` gives `(u, v ∘ e)`. -/
theorem append_comp_appendEquiv {f n : ℕ} (e : Fin n ≃ Fin n) (u : Fin f → L) (v : Fin n → L) :
    Fin.append u v ∘ appendEquiv f e = Fin.append u (v ∘ e) := by
  funext r
  refine Fin.addCases (fun r => ?_) (fun t => ?_) r
  · simp [appendEquiv]
  · simp [appendEquiv]

/-- Generic coordinate flags after fixed coordinates exist. Let `x_i` be families of vectors in
`L^{n_i}`, one for each mode `i` of a finite set, let `Φ_i` be `f_i × n_i` matrices over `L`, let
`M_i` be matrices over `L` with `n_i` rows and rank at least `p_i ≤ n_i`, and let `k ⊆ L` be an
infinite subfield. Then there are matrices `G_i` over `k` with the following properties. The
first `p_i` rows of `G_i` times `M_i` have rank at least `p_i`. For every two distinct modes
`i ≠ j` and all sets `I` and `J` of coordinates, the pair rank of the vectors
`(Φ_i x_{ih}, G_i x_{ih})` and `(Φ_j x_{jh}, G_j x_{jh})`, with the coordinates of `G_i x_{ih}`
outside `I` and of `G_j x_{jh}` outside `J` replaced by zero, equals the pair rank with the first
`|I|` and `|J|` coordinates of `G_i x_{ih}` and `G_j x_{jh}` retained. -/
theorem exists_relative_flags {k : Type*} [Field k] [Infinite k] [Algebra k L] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {n f m p : ι → ℕ} {q : ℕ} (x : (i : ι) → Fin q → Fin (n i) → L)
    (Φ : (i : ι) → Matrix (Fin (f i)) (Fin (n i)) L)
    (M : (i : ι) → Matrix (Fin (n i)) (Fin (m i)) L) (hpn : ∀ i, p i ≤ n i)
    (hM : ∀ i, p i ≤ (M i).rank) :
    ∃ G : (i : ι) → Matrix (Fin (n i)) (Fin (n i)) k,
      (∀ i, p i ≤ ((((G i).map (algebraMap k L)).submatrix (Fin.castLE (hpn i)) id :
        Matrix (Fin (p i)) (Fin (n i)) L) * M i).rank) ∧
      ∀ i j, i ≠ j → ∀ (I : Finset (Fin (n i))) (J : Finset (Fin (n j))),
        pairRank (fun h => Fin.append (Φ i *ᵥ x i h) (mask I ((G i).map (algebraMap k L) *ᵥ x i h)))
            (fun h => Fin.append (Φ j *ᵥ x j h) (mask J ((G j).map (algebraMap k L) *ᵥ x j h))) =
          pairRank (fun h => Fin.append (Φ i *ᵥ x i h)
              (mask (initial (n i) I.card) ((G i).map (algebraMap k L) *ᵥ x i h)))
            (fun h => Fin.append (Φ j *ᵥ x j h)
              (mask (initial (n j) J.card) ((G j).map (algebraMap k L) *ᵥ x j h))) := by
  classical
  let R : ((i : ι) → Matrix (Fin (n i)) (Fin (n i)) L) → (i j : ι) → Finset (Fin (n i)) →
      Finset (Fin (n j)) → ℕ := fun G' i j I J =>
    pairRank (fun h => Fin.append (Φ i *ᵥ x i h) (mask I (G' i *ᵥ x i h)))
      (fun h => Fin.append (Φ j *ᵥ x j h) (mask J (G' j *ᵥ x j h)))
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
  let vecP : (i : ι) → Finset (Fin (n i)) → Fin q → Fin (f i + n i) → MvPolynomial σ L :=
    fun i I h => Fin.append (fun r => MvPolynomial.C ((Φ i *ᵥ x i h) r))
      (fun a => if a ∈ I then gen i h a else 0)
  let Cp : (i j : ι) → Finset (Fin (n i)) → Finset (Fin (n j)) →
      Matrix (Fin q) (Fin (f i + n i) × Fin (f j + n j)) (MvPolynomial σ L) := fun i j I J =>
    Matrix.of fun h c => vecP i I h c.1 * vecP j J h c.2
  let pt : ((i : ι) → Matrix (Fin (n i)) (Fin (n i)) L) → σ → L := fun G' c => G' c.1 c.2.1 c.2.2
  have hgen : ∀ G' i h a, MvPolynomial.eval (pt G') (gen i h a) = (G' i *ᵥ x i h) a := by
    intro G' i h a
    simp [gen, pt, Matrix.mulVec, dotProduct]
  have hvec : ∀ G' i I h r, MvPolynomial.eval (pt G') (vecP i I h r) =
      Fin.append (Φ i *ᵥ x i h) (mask I (G' i *ᵥ x i h)) r := by
    intro G' i I h r
    refine Fin.addCases (fun r => ?_) (fun t => ?_) r
    · simp only [vecP, Fin.append_left, MvPolynomial.eval_C]
    · simp only [vecP, Fin.append_right, mask, apply_ite (MvPolynomial.eval (pt G')), map_zero,
        hgen]
  have hCp : ∀ G' i j I J, ((Cp i j I J).map (MvPolynomial.eval (pt G'))).rank =
      R G' i j I J := by
    intro G' i j I J
    simp only [R]
    rw [pairRank_eq_rank]
    congr 1
    ext h c
    simp only [Cp, Matrix.map_apply, Matrix.of_apply, map_mul, hvec]
  have hpoly : ∀ i j I J, ∃ P : MvPolynomial σ L, P ≠ 0 ∧
      ∀ G', MvPolynomial.eval (pt G') P ≠ 0 → Mx i j I J ≤ R G' i j I J := by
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
  choose P hP0 hPM using hpoly
  -- The polynomials of the rank condition on the first rows.
  have hrank : ∀ i, ∃ Pr : MvPolynomial σ L, Pr ≠ 0 ∧ ∀ G', MvPolynomial.eval (pt G') Pr ≠ 0 →
      p i ≤ (((G' i).submatrix (Fin.castLE (hpn i)) id : Matrix (Fin (p i)) (Fin (n i)) L) *
        M i).rank := by
    intro i
    obtain ⟨r, e, hdet⟩ := OpenTanuki.exists_submatrix_det_ne_zero_of_le_rank (M i) (hM i)
    let genMat : Matrix (Fin (p i)) (Fin (n i)) (MvPolynomial σ L) :=
      Matrix.of fun t l => MvPolynomial.X ⟨i, (Fin.castLE (hpn i) t, l)⟩
    have hmap : ∀ G', (genMat * (M i).map MvPolynomial.C).map (MvPolynomial.eval (pt G')) =
        ((G' i).submatrix (Fin.castLE (hpn i)) id : Matrix (Fin (p i)) (Fin (n i)) L) * M i := by
      intro G'
      rw [Matrix.map_mul]
      congr 1
      · ext t l
        simp [genMat, pt]
      · ext l c
        simp
    refine ⟨((genMat * (M i).map MvPolynomial.C).submatrix id e).det, fun h0 => ?_,
      fun G' hG' => ?_⟩
    · -- Evaluate at a flag whose first rows select the rows `r` of `M i`.
      let A₀ : Matrix (Fin (n i)) (Fin (n i)) L := Matrix.of fun a l =>
        if h : (a : ℕ) < p i then (if l = r ⟨a, h⟩ then 1 else 0) else 0
      let G₀ : (i' : ι) → Matrix (Fin (n i')) (Fin (n i')) L :=
        Function.update (fun i' => (0 : Matrix (Fin (n i')) (Fin (n i')) L)) i A₀
      have hG₀i : G₀ i = A₀ := Function.update_self _ _ _
      have hG₀ : ((G₀ i).submatrix (Fin.castLE (hpn i)) id : Matrix (Fin (p i)) (Fin (n i)) L) *
          M i = (M i).submatrix r id := by
        rw [hG₀i]
        ext t c
        simp only [A₀, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.of_apply, id,
          Fin.val_castLE, t.2, dite_true, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_eq_single (r t)]
        · simp
        · intro l _ hl
          have : l ≠ r ⟨t, t.2⟩ := by simpa using hl
          simp [this]
        · simp
      have := congrArg (MvPolynomial.eval (pt G₀)) h0
      rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map, hmap, hG₀,
        map_zero, Matrix.submatrix_submatrix] at this
      exact hdet this
    · rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map, hmap] at hG'
      exact le_rank_of_det_submatrix_ne_zero _ id e hG'
  choose Pr hPr0 hPrM using hrank
  let κ := ((i : ι) × (j : ι) × Finset (Fin (n i)) × Finset (Fin (n j))) ⊕ ι
  let PP : κ → MvPolynomial σ L
    | Sum.inl c => P c.1 c.2.1 c.2.2.1 c.2.2.2
    | Sum.inr i => Pr i
  obtain ⟨z, hz⟩ := exists_eval_ne_zero (k := k) Finset.univ PP (by
    rintro (c | i) _
    · exact hP0 _ _ _ _
    · exact hPr0 i)
  let G : (i : ι) → Matrix (Fin (n i)) (Fin (n i)) k := fun i a b => z ⟨i, (a, b)⟩
  let G' : (i : ι) → Matrix (Fin (n i)) (Fin (n i)) L := fun i => (G i).map (algebraMap k L)
  have hpt : pt G' = fun c => algebraMap k L (z c) := rfl
  have hmax : ∀ i j I J, R G' i j I J = Mx i j I J := fun i j I J =>
    le_antisymm (hle_Mx G' i j I J) (hPM i j I J G' (by
      rw [hpt]
      exact hz (Sum.inl ⟨i, j, I, J⟩) (Finset.mem_univ _)))
  refine ⟨G, fun i => hPrM i G' (by rw [hpt]; exact hz (Sum.inr i) (Finset.mem_univ _)),
    fun i j hij I J => ?_⟩
  change R G' i j I J = R G' i j (initial (n i) I.card) (initial (n j) J.card)
  rw [hmax, hmax]
  obtain ⟨e, he⟩ := exists_equiv_initial I
  obtain ⟨e', he'⟩ := exists_equiv_initial J
  have hperm : ∀ G₁ G₂ : (i : ι) → Matrix (Fin (n i)) (Fin (n i)) L,
      G₂ i = (G₁ i).submatrix e id → G₂ j = (G₁ j).submatrix e' id →
      R G₁ i j I J = R G₂ i j (initial (n i) I.card) (initial (n j) J.card) := by
    intro G₁ G₂ h1 h2
    simp only [R, h1, h2]
    have hm : ∀ {fm m : ℕ} (e : Fin m ≃ Fin m) (K : Finset (Fin m)),
        (∀ a, a ∈ initial m K.card ↔ e a ∈ K) → ∀ (Mt : Matrix (Fin m) (Fin m) L)
        (u : Fin fm → L) (y : Fin m → L),
        Fin.append u (mask (initial m K.card) (Mt.submatrix e id *ᵥ y)) =
          Fin.append u (mask K (Mt *ᵥ y)) ∘ appendEquiv fm e := by
      intro fm m e K hK Mt u y
      rw [append_comp_appendEquiv]
      congr 1
      funext a
      simp only [mask, Function.comp_apply, hK a]
      split_ifs <;> simp [Matrix.mulVec, dotProduct]
    simp only [hm e I he, hm e' J he', pairRank_comp_left, pairRank_comp_right]
  have hvals : vals i j I J = vals i j (initial (n i) I.card) (initial (n j) J.card) := by
    ext v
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

end OpenTanuki.Additivity.ExplicitPair.StripBound
