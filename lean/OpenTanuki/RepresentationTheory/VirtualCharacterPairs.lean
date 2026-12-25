import OpenTanuki.RepresentationTheory.VirtualCharacters

/-! Character data from virtual characters of norm one or two.

Let `G` be a finite group and let `ψ_1, …, ψ_m` be integer combinations of the characters of
sources, pairwise orthogonal, with `⟨ψ_j, ψ_j⟩ = n_j ∈ {1, 2}`, `ψ_j(1) = n_j d_j`, and
`∑ n_j d_j² = |G|`. Let every `ψ_j` of norm two be a genuine character up to a combination of
those of norm one: `ψ_j = θ_j + ∑_i μ_{ji} ψ_i` with `θ_j` a combination of sources with natural
coefficients and `μ_{ji} ≠ 0` only for `ψ_i` of norm one. Then every `ψ_j` is a sum of `n_j`
distinct irreducible characters of degree `d_j`, these are all the irreducible characters, and
`G` has `∑ n_j` conjugacy classes (`CharacterData.of_virtual_pairs`). A Galois-conjugate pair of
irreducible characters, such as the two characters of degree `10` of the Mathieu group `M_11` with
values `±i√2`, has a rational sum of norm two, which this criterion splits without computing
with irrational values.

In the proof the coefficients `A_{jc}` of `ψ_j` in the irreducible characters `χ_c` are natural
numbers: for a row of norm one by its positive degree, and for a row of norm two because at a
column of a row of norm one the coefficient is an inner product `⟨ψ_j, ψ_i⟩ = 0`, while elsewhere it
is a coefficient of `θ_j`. A coefficient of norm at most two is `0` or `1`, so `ψ_j` is a sum of
`n_j` distinct irreducible characters, and orthogonality makes the supports disjoint. Finally
`∑_j ∑_{c ∈ S_j} (δ_c - d_j)² = ∑_{c covered} δ_c² - ∑_j n_j d_j² ≤ ∑_c δ_c² - |G| = 0`, which forces
every column to be covered and every degree in `S_j` to be `d_j`. -/

namespace OpenTanuki.RepresentationTheory

open Module GroupTheory

variable {G : Type*} [Group G] [Fintype G] {T m : ℕ}

/-- The coefficients of integer combinations of sources in the irreducible characters of a
complete family: natural multiplicities `N_{tc}` of the sources give integer coefficients
`A_{jc} = ∑_t a_{jt} N_{tc}`, with the inner products `∑_g ψ_i(g) conj(ψ_j(g)) = |G| ∑_c A_{ic} A_{jc}`
and the degrees `ψ_j(1) = ∑_c A_{jc} δ_c`. -/
theorem exists_virtual_coefficients (src : Fin T → CharSource G) (a : Fin m → Fin T → ℤ) :
    ∃ (δ : Fin (Nat.card (ConjClasses G)) → ℕ)
      (ρ : (c : Fin (Nat.card (ConjClasses G))) → MatrixRep ℂ G (δ c))
      (N : Fin T → Fin (Nat.card (ConjClasses G)) → ℕ),
      IsCompleteMatrixFamily δ ρ ∧
      (∀ i j, ∑ g : G, virtualCharacter src a i g * star (virtualCharacter src a j g) =
        (Fintype.card G : ℂ) * ∑ c, ((∑ t, a i t * N t c : ℤ) : ℂ) * (∑ t, a j t * N t c : ℤ)) ∧
      (∀ j, virtualCharacter src a j 1 = ∑ c, ((∑ t, a j t * N t c : ℤ) : ℂ) * δ c) := by
  classical
  obtain ⟨δ, ρ, hρ⟩ := exists_completeMatrixFamily_card (G := G)
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hNG : (Nat.card G : ℂ) = Fintype.card G := by rw [Nat.card_eq_fintype_card]
  choose N hN using fun t c => exists_classInnerProduct_source_eq_nat (ρ := ρ) (src t) c
  refine ⟨δ, ρ, N, hρ, ?_⟩
  have hexp (t : Fin T) (g : G) :
      (src t).character g = ∑ c, (N t c : ℂ) * (ρ c).toRepresentation.character g := by
    have h := congrFun (eq_sum_classInnerProduct hρ (characterClass (src t).toRepresentation))
      (ConjClasses.mk g)
    simp only [characterClass_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hN,
      CharSource.character_toRepresentation] at h
    exact h
  let A (j : Fin m) (c : Fin (Nat.card (ConjClasses G))) : ℤ := ∑ t, a j t * N t c
  have hψ (j : Fin m) (g : G) :
      virtualCharacter src a j g = ∑ c, (A j c : ℂ) * (ρ c).toRepresentation.character g := by
    simp only [virtualCharacter, hexp, A, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ => by ring
  have hfam (c d : Fin (Nat.card (ConjClasses G))) : ∑ g : G, (ρ c).toRepresentation.character g *
      star ((ρ d).toRepresentation.character g) = if c = d then (Fintype.card G : ℂ) else 0 := by
    have h := classInnerProduct_family hρ c d
    simp only [classInnerProduct, characterClass_mk, hNG] at h
    split_ifs at h ⊢ with hcd
    · field_simp at h
      linear_combination h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd (inv_eq_zero.mp h) hG
      · exact h
  refine ⟨fun i j => ?_, fun j => ?_⟩
  · have hpt (g : G) : virtualCharacter src a i g * star (virtualCharacter src a j g) =
        ∑ c, ∑ d, ((A i c : ℂ) * A j d) * ((ρ c).toRepresentation.character g *
          star ((ρ d).toRepresentation.character g)) := by
      rw [hψ, hψ, star_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      rw [star_mul', star_intCast]
      ring
    simp only [hpt]
    rw [Finset.sum_comm]
    calc ∑ c, ∑ g : G, ∑ d, ((A i c : ℂ) * A j d) * ((ρ c).toRepresentation.character g *
          star ((ρ d).toRepresentation.character g))
        = ∑ c, ∑ d, ((A i c : ℂ) * A j d) * ∑ g : G, (ρ c).toRepresentation.character g *
            star ((ρ d).toRepresentation.character g) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm
      _ = (Fintype.card G : ℂ) * ∑ c, (A i c : ℂ) * A j c := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          simp only [hfam, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          ring
  · rw [hψ]
    simp only [MatrixRep.character_one]
    rfl

/-- The multiset of the values of `d ∘ σ` on a finite type is the sum over `j` of `|σ⁻¹(j)|` copies of
`d j`. -/
theorem multiset_map_comp_eq_sum_replicate {K : ℕ} (σ : Fin K → Fin m) (d : Fin m → ℕ) :
    Multiset.map (fun c => d (σ c)) Finset.univ.val =
      ∑ j, Multiset.replicate (Finset.univ.filter fun c => σ c = j).card (d j) := by
  classical
  ext x
  rw [Multiset.count_sum', Multiset.count_map]
  simp only [Multiset.count_replicate]
  change (Finset.univ.filter fun a => x = d (σ a)).card = _
  rw [Finset.card_eq_sum_card_fiberwise (f := σ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.filter_filter]
  split_ifs with h
  · congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨-, rfl⟩
      rfl
    · intro hc
      exact ⟨by rw [hc, h], hc⟩
  · rw [Finset.card_eq_zero]
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨hx, hc⟩
    exact h (by rw [← hc, hx])

/-- Let `ψ_1, …, ψ_m` be integer combinations of the characters of sources of a finite group `G`,
pairwise orthogonal with norms `n_j ∈ {1, 2}`, `∑_g ψ_i(g) conj(ψ_j(g)) = n_i |G| δ_{ij}`, with
`ψ_j(1) = n_j d_j` and `∑ n_j d_j² = |G|`, and let each `ψ_j` of norm two be a combination of
sources with natural coefficients plus a combination of the `ψ_i` of norm one. Then `G` has
`∑ n_j` conjugacy classes, and its character degrees are the `d_j`, each repeated `n_j` times. -/
theorem CharacterData.of_virtual_pairs (src : Fin T → CharSource G) (a : Fin m → Fin T → ℤ)
    (n d : Fin m → ℕ) (hn : ∀ j, n j = 1 ∨ n j = 2)
    (horth : ∀ i j, ∑ g : G, virtualCharacter src a i g * star (virtualCharacter src a j g) =
      if i = j then (n i : ℂ) * Fintype.card G else 0)
    (hdeg : ∀ j, virtualCharacter src a j 1 = n j * d j)
    (hgen : ∀ j, n j = 2 → ∃ (b : Fin T → ℕ) (μ : Fin m → ℤ), (∀ i, μ i ≠ 0 → n i = 1) ∧
      ∀ t, a j t = b t + ∑ i, μ i * a i t)
    (hsum : ∑ j, n j * d j ^ 2 = Fintype.card G) :
    CharacterData G (∑ j, n j) (∑ j, Multiset.replicate (n j) (d j)) := by
  classical
  obtain ⟨δ, ρ, N, hρ, hgram, hdegA⟩ := exists_virtual_coefficients src a
  let A (j : Fin m) (c : Fin (Nat.card (ConjClasses G))) : ℤ := ∑ t, a j t * N t c
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hA (i j : Fin m) : ∑ c, A i c * A j c = if i = j then (n i : ℤ) else 0 := by
    have h := (hgram i j).symm.trans (horth i j)
    apply Int.cast_injective (α := ℂ)
    push_cast
    split_ifs at h ⊢
    · exact mul_left_cancel₀ hG (h.trans (mul_comm _ _))
    · exact (mul_eq_zero.mp h).resolve_left hG
  have hδpos (c : Fin (Nat.card (ConjClasses G))) : 0 < δ c := MatrixRep.pos_of_isSimpleModule (hρ.irreducible c)
  have hdegZ (j : Fin m) : ∑ c, A j c * δ c = (n j : ℤ) * d j := by
    have h := (hdegA j).symm.trans (hdeg j)
    exact_mod_cast h
  -- rows of norm one
  have hrow1 (j : Fin m) (hj : n j = 1) : ∃ c, A j c = 1 ∧ ∀ c', c' ≠ c → A j c' = 0 := by
    obtain ⟨c, h1, h0⟩ := exists_unique_of_sum_sq_eq_one (A j) (by
      simpa [sq, hj] using hA j j)
    refine ⟨c, ?_, h0⟩
    have h2 := hdegZ j
    rw [Finset.sum_eq_single c (fun c' _ hc' => by rw [h0 c' hc', zero_mul]) (by simp), hj] at h2
    have hd : 0 < (δ c : ℤ) := by exact_mod_cast hδpos c
    have hdj : (0 : ℤ) ≤ d j := Int.natCast_nonneg _
    have hfac : (A j c - 1) * (A j c + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp hfac with h | h
    · linarith
    · have hm : A j c = -1 := by linarith
      rw [hm] at h2
      nlinarith
  -- all coefficients are natural numbers
  have hnonneg (j : Fin m) (c : Fin (Nat.card (ConjClasses G))) : 0 ≤ A j c := by
    rcases hn j with hj | hj
    · obtain ⟨c0, h1, h0⟩ := hrow1 j hj
      by_cases hc : c = c0
      · rw [hc, h1]; norm_num
      · rw [h0 c hc]
    · by_cases hcov : ∃ i, n i = 1 ∧ A i c = 1
      · obtain ⟨i, hi, hic⟩ := hcov
        obtain ⟨c0, h1, h0⟩ := hrow1 i hi
        have hc0 : c = c0 := by
          by_contra hne
          rw [h0 c hne] at hic
          exact zero_ne_one hic
        have hji : j ≠ i := fun h => by rw [h, hi] at hj; exact absurd hj (by norm_num)
        have h := hA j i
        rw [ite_eq_right hji, Finset.sum_eq_single c0 (fun c' _ hc' => by rw [h0 c' hc', mul_zero])
          (by simp), h1, mul_one] at h
        rw [hc0, h]
      · push Not at hcov
        obtain ⟨b, μ, hμ, hab⟩ := hgen j hj
        have hexpand : A j c = ∑ t, (b t : ℤ) * N t c + ∑ i, μ i * A i c := by
          simp only [A, hab, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by ring
        have hzero : ∑ i, μ i * A i c = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases hμi : μ i = 0
          · rw [hμi, zero_mul]
          · have hi := hμ i hμi
            obtain ⟨c0, h1, h0⟩ := hrow1 i hi
            have hc : c ≠ c0 := fun h => hcov i hi (by rw [h, h1])
            rw [h0 c hc, mul_zero]
        rw [hexpand, hzero, add_zero]
        exact Finset.sum_nonneg fun t _ => mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  -- coefficients are 0 or 1
  have hle1 (j : Fin m) (c : Fin (Nat.card (ConjClasses G))) : A j c ≤ 1 := by
    have h := hA j j
    rw [ite_eq_left rfl] at h
    have hsq : A j c * A j c ≤ n j := by
      rw [← h]
      exact Finset.single_le_sum (f := fun c => A j c * A j c)
        (fun c' _ => mul_self_nonneg (A j c')) (Finset.mem_univ c)
    have hn2 : (n j : ℤ) ≤ 2 := by rcases hn j with h | h <;> simp [h]
    nlinarith [hnonneg j c]
  have h01 (j : Fin m) (c : Fin (Nat.card (ConjClasses G))) : A j c * A j c = A j c := by
    have h1 := hnonneg j c
    have h2 := hle1 j c
    rcases (show A j c = 0 ∨ A j c = 1 by omega) with h | h <;> rw [h] <;> norm_num
  have hrowsum (j : Fin m) : ∑ c, A j c = n j := by
    have h := hA j j
    rw [ite_eq_left rfl] at h
    rw [← h]
    exact Finset.sum_congr rfl fun c _ => (h01 j c).symm
  -- distinct rows have disjoint supports
  have hdisj (i j : Fin m) (c : Fin (Nat.card (ConjClasses G))) (hij : i ≠ j) (hi : A i c = 1) :
      A j c = 0 := by
    have h := hA i j
    rw [ite_eq_right hij] at h
    have hterm : A i c * A j c ≤ ∑ c', A i c' * A j c' :=
      Finset.single_le_sum (f := fun c' => A i c' * A j c')
        (fun c' _ => mul_nonneg (hnonneg i c') (hnonneg j c')) (Finset.mem_univ c)
    rw [h, hi, one_mul] at hterm
    exact le_antisymm hterm (hnonneg j c)
  have hcol (c : Fin (Nat.card (ConjClasses G))) : ∑ j, A j c ≤ 1 := by
    by_cases hc : ∃ i, A i c = 1
    · obtain ⟨i, hi⟩ := hc
      rw [Finset.sum_eq_single i (fun j _ hji => hdisj i j c (Ne.symm hji) hi) (by simp), hi]
    · push Not at hc
      rw [Finset.sum_eq_zero fun j _ => by
        have h1 := hnonneg j c
        have h2 := hle1 j c
        have h3 := hc j
        omega]
      norm_num
  -- the degree count
  have hδsq := sum_degree_sq δ ρ hρ
  have hkey : ∑ j, ∑ c, A j c * ((δ c : ℤ) - d j) ^ 2 =
      ∑ c, (∑ j, A j c) * (δ c : ℤ) ^ 2 - ∑ j, (n j : ℤ) * d j ^ 2 := by
    have e1 (j : Fin m) : ∑ c, A j c * ((δ c : ℤ) - d j) ^ 2 =
        ∑ c, A j c * (δ c : ℤ) ^ 2 - 2 * d j * ∑ c, A j c * δ c + (d j : ℤ) ^ 2 * ∑ c, A j c := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    simp only [e1, hdegZ, hrowsum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun j c => A j c * (δ c : ℤ) ^ 2)]
    simp only [Finset.sum_mul]
    have : ∑ x : Fin m, 2 * (d x : ℤ) * ((n x : ℤ) * d x) = 2 * ∑ j, (n j : ℤ) * d j ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    have : ∑ x : Fin m, (d x : ℤ) ^ 2 * n x = ∑ j, (n j : ℤ) * d j ^ 2 :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    ring
  have hGZ : ∑ c, (δ c : ℤ) ^ 2 = ∑ j, (n j : ℤ) * d j ^ 2 := by
    have := hsum.trans hδsq
    exact_mod_cast this.symm
  have hlhs : 0 ≤ ∑ j, ∑ c, A j c * ((δ c : ℤ) - d j) ^ 2 :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun c _ =>
      mul_nonneg (hnonneg j c) (sq_nonneg _)
  have hrhs : ∑ c, (∑ j, A j c) * (δ c : ℤ) ^ 2 - ∑ j, (n j : ℤ) * d j ^ 2 =
      -∑ c, (1 - ∑ j, A j c) * (δ c : ℤ) ^ 2 := by
    rw [← hGZ, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  have hcover_sum : ∑ c, (1 - ∑ j, A j c) * (δ c : ℤ) ^ 2 = 0 := by
    have h0 : 0 ≤ ∑ c, (1 - ∑ j, A j c) * (δ c : ℤ) ^ 2 :=
      Finset.sum_nonneg fun c _ => mul_nonneg (by linarith [hcol c]) (sq_nonneg _)
    linarith [hkey ▸ hlhs, hrhs]
  have hcover (c : Fin (Nat.card (ConjClasses G))) : ∑ j, A j c = 1 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => mul_nonneg (by linarith [hcol c])
      (sq_nonneg _))).mp hcover_sum c (Finset.mem_univ c)
    have hd : (δ c : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast (hδpos c).ne')
    have := (mul_eq_zero.mp h).resolve_right hd
    linarith
  have hzero : ∑ j, ∑ c, A j c * ((δ c : ℤ) - d j) ^ 2 = 0 := by
    rw [hkey, hrhs, hcover_sum, neg_zero]
  have hdegc (j : Fin m) (c : Fin (Nat.card (ConjClasses G))) (h : A j c = 1) : δ c = d j := by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Finset.sum_nonneg fun c _ =>
      mul_nonneg (hnonneg j c) (sq_nonneg _))).mp hzero j (Finset.mem_univ j)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ =>
      mul_nonneg (hnonneg j c) (sq_nonneg _))).mp h1 c (Finset.mem_univ c)
    rw [h, one_mul] at h2
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
    have : (δ c : ℤ) = d j := by linarith
    exact_mod_cast this
  -- the row of each column
  have hex (c : Fin (Nat.card (ConjClasses G))) : ∃ j, A j c = 1 := by
    by_contra hne
    push Not at hne
    have : ∑ j, A j c = 0 := Finset.sum_eq_zero fun j _ => by
      have h1 := hnonneg j c
      have h2 := hle1 j c
      have h3 := hne j
      omega
    rw [hcover c] at this
    exact one_ne_zero this
  choose σ hσ using hex
  have hσiff (j : Fin m) (c : Fin (Nat.card (ConjClasses G))) : A j c = 1 ↔ σ c = j := by
    constructor
    · intro h
      by_contra hne
      have := hdisj (σ c) j c hne (hσ c)
      rw [h] at this
      exact one_ne_zero this
    · rintro rfl
      exact hσ c
  have hfiber (j : Fin m) : (Finset.univ.filter fun c => σ c = j).card = n j := by
    have h := hrowsum j
    have hAσ (c : Fin (Nat.card (ConjClasses G))) : A j c = if σ c = j then 1 else 0 := by
      split_ifs with hc
      · exact (hσiff j c).mpr hc
      · have h1 := hnonneg j c
        have h2 := hle1 j c
        have h3 : A j c ≠ 1 := fun h' => hc ((hσiff j c).mp h')
        omega
    rw [Finset.sum_congr rfl (fun c _ => hAσ c), Finset.sum_boole] at h
    exact_mod_cast h
  have hK : Nat.card (ConjClasses G) = ∑ j, n j := by
    have h := Finset.card_eq_sum_card_fiberwise (f := σ) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ, Fintype.card_fin, hfiber] at h
    exact h
  have hD : Multiset.map δ Finset.univ.val = ∑ j, Multiset.replicate (n j) (d j) := by
    have : Multiset.map δ Finset.univ.val = Multiset.map (fun c => d (σ c)) Finset.univ.val :=
      Multiset.map_congr rfl fun c _ => hdegc (σ c) c (hσ c)
    rw [this, multiset_map_comp_eq_sum_replicate]
    exact Finset.sum_congr rfl fun j _ => by rw [hfiber]
  have hc := CharacterData.of_isCompleteMatrixFamily hρ
  rw [hD] at hc
  rwa [hK] at hc

/-- The criterion `CharacterData.of_virtual_pairs` with the sums over the group given by class sums:
let every class function satisfy `∑_{g ∈ G} f(g) = ∑_c n_c f(r_c)` with `r_{c_0} = 1`, let the sources
have the values `χ_t(r_c) = ι(v_{tc})` in a ring `R` embedded in the real numbers, and let
`V_{jc} = ∑_t a_{jt} v_{tc}` satisfy `∑_c n_c V_{ic} V_{jc} = e_i |G| δ_{ij}` with `e_i ∈ {1, 2}`,
`V_{j c_0} = e_j d_j`, `∑ e_j d_j² = |G|`, and the condition on the rows of norm two. Then `G` has
`∑ e_j` conjugacy classes, and its character degrees are the `d_j`, each repeated `e_j` times. -/
theorem CharacterData.of_table_pairs {R : Type*} [CommRing R] (ι : R →+* ℂ)
    (hreal : ∀ x, star (ι x) = ι x) (src : Fin T → CharSource G) {k : ℕ} (rep : Fin k → G)
    (n : Fin k → ℕ)
    (hclass : ∀ f : G → ℂ, (∀ g x, f (x * g * x⁻¹) = f g) → ∑ g, f g = ∑ c, (n c : ℂ) * f (rep c))
    (val : Fin T → Fin k → R) (hval : ∀ t c, (src t).character (rep c) = ι (val t c))
    (a : Fin m → Fin T → ℤ) (V : Fin m → Fin k → R)
    (hV : ∀ j c, V j c = ∑ t, (a j t : R) * val t c) (e : Fin m → ℕ) (he : ∀ j, e j = 1 ∨ e j = 2)
    (hgram : ∀ i j, ∑ c, (n c : R) * (V i c * V j c) =
      if i = j then (e i : R) * (Fintype.card G : R) else 0)
    (c0 : Fin k) (hc0 : rep c0 = 1) (d : Fin m → ℕ) (hdeg : ∀ j, V j c0 = (e j : R) * d j)
    (hgen : ∀ j, e j = 2 → ∃ (b : Fin T → ℕ) (μ : Fin m → ℤ), (∀ i, μ i ≠ 0 → e i = 1) ∧
      ∀ t, a j t = b t + ∑ i, μ i * a i t)
    (hsum : ∑ j, e j * d j ^ 2 = Fintype.card G) :
    CharacterData G (∑ j, e j) (∑ j, Multiset.replicate (e j) (d j)) := by
  have hψ (j : Fin m) (c : Fin k) : virtualCharacter src a j (rep c) = ι (V j c) := by
    simp only [virtualCharacter, hval, hV, map_sum, map_mul, map_intCast]
  refine CharacterData.of_virtual_pairs src a e d he (fun i j => ?_) (fun j => ?_) hgen hsum
  · rw [hclass _ (fun g x => by simp only [virtualCharacter, CharSource.character_conj])]
    simp only [hψ, hreal]
    have h := congrArg ι (hgram i j)
    simp only [map_sum, map_mul, map_natCast] at h
    rw [h]
    split_ifs <;> simp
  · rw [← hc0, hψ, hdeg, map_mul, map_natCast, map_natCast]

/-- Let `ψ_1, …, ψ_m` be integer combinations of the characters of sources of a finite group `G`,
pairwise orthogonal with norms `n_j`, `∑_g ψ_i(g) conj(ψ_j(g)) = n_i |G| δ_{ij}`, with
`ψ_j(1) = n_j d_j`, `∑ n_j d_j² = |G|`, and let `G` have `∑ n_j` conjugacy classes. Then each `ψ_j` is
a sum of `n_j` distinct irreducible characters of degree `d_j`, and the character degrees of `G` are
the `d_j`, each repeated `n_j` times. -/
theorem CharacterData.of_virtual_card (src : Fin T → CharSource G) (a : Fin m → Fin T → ℤ)
    (n d : Fin m → ℕ)
    (horth : ∀ i j, ∑ g : G, virtualCharacter src a i g * star (virtualCharacter src a j g) =
      if i = j then (n i : ℂ) * Fintype.card G else 0)
    (hdeg : ∀ j, virtualCharacter src a j 1 = n j * d j)
    (hsum : ∑ j, n j * d j ^ 2 = Fintype.card G)
    (hk : Nat.card (ConjClasses G) = ∑ j, n j) :
    CharacterData G (∑ j, n j) (∑ j, Multiset.replicate (n j) (d j)) := by
  classical
  obtain ⟨δ, ρ, N, hρ, hgram, hdegA⟩ := exists_virtual_coefficients src a
  let A (j : Fin m) (c : Fin (Nat.card (ConjClasses G))) : ℤ := ∑ t, a j t * N t c
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hA (i j : Fin m) : ∑ c, A i c * A j c = if i = j then (n i : ℤ) else 0 := by
    have h := (hgram i j).symm.trans (horth i j)
    apply Int.cast_injective (α := ℂ)
    push_cast
    split_ifs at h ⊢
    · exact mul_left_cancel₀ hG (h.trans (mul_comm _ _))
    · exact (mul_eq_zero.mp h).resolve_left hG
  have hδpos (c : Fin (Nat.card (ConjClasses G))) : 0 < δ c :=
    MatrixRep.pos_of_isSimpleModule (hρ.irreducible c)
  have hdegZ (j : Fin m) : ∑ c, A j c * δ c = (n j : ℤ) * d j := by
    have h := (hdegA j).symm.trans (hdeg j)
    exact_mod_cast h
  have hδsq := sum_degree_sq δ ρ hρ
  -- the degree vector is the combination `∑_j d_j A_j`
  have hu : ∑ c, ((δ c : ℤ) - ∑ j, (d j : ℤ) * A j c) ^ 2 = 0 := by
    have e : ∀ c, ((δ c : ℤ) - ∑ j, (d j : ℤ) * A j c) ^ 2 = (δ c : ℤ) ^ 2 -
        2 * ∑ j, (d j : ℤ) * (A j c * δ c) + ∑ i, ∑ j, (d i : ℤ) * d j * (A i c * A j c) := by
      intro c
      rw [sub_sq, sq (∑ j, (d j : ℤ) * A j c), Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · congr 1
        exact Finset.sum_congr rfl fun j _ => by ring
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [Finset.sum_comm (f := fun c j => (d j : ℤ) * (A j c * δ c))]
    rw [Finset.sum_comm (f := fun c i => ∑ j, (d i : ℤ) * d j * (A i c * A j c))]
    simp only [← Finset.mul_sum, hdegZ]
    have h1 : ∀ i, ∑ c, ∑ j, (d i : ℤ) * d j * (A i c * A j c) = (d i : ℤ) * d i * n i := by
      intro i
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hA, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true]
    simp only [h1]
    have hGZ : ∑ c, (δ c : ℤ) ^ 2 = ∑ j, (n j : ℤ) * d j ^ 2 := by
      have := hsum.trans hδsq
      exact_mod_cast this.symm
    rw [hGZ, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ => by ring
  have hδ (c : Fin (Nat.card (ConjClasses G))) : (δ c : ℤ) = ∑ j, (d j : ℤ) * A j c := by
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => sq_nonneg _)).mp hu c (Finset.mem_univ c)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
  -- supports
  let S (j : Fin m) := Finset.univ.filter fun c => A j c ≠ 0
  have hS (j : Fin m) : (S j).card ≤ n j := by
    have h := hA j j
    rw [ite_eq_left rfl] at h
    have : ∑ c ∈ S j, (1 : ℤ) ≤ ∑ c, A j c * A j c := by
      calc ∑ c ∈ S j, (1 : ℤ) ≤ ∑ c ∈ S j, A j c * A j c :=
            Finset.sum_le_sum fun c hc => by
              have := (Finset.mem_filter.mp hc).2
              have : 0 < A j c * A j c := mul_self_pos.mpr this
              omega
        _ ≤ ∑ c, A j c * A j c := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun c _ _ => mul_self_nonneg _
    rw [h, Finset.sum_const, nsmul_eq_mul, mul_one] at this
    exact_mod_cast this
  have hcov (c : Fin (Nat.card (ConjClasses G))) : ∃ j, A j c ≠ 0 := by
    by_contra hne
    push Not at hne
    have := hδ c
    simp only [hne, mul_zero, Finset.sum_const_zero] at this
    have := hδpos c
    omega
  -- counting the incidences
  let I (c : Fin (Nat.card (ConjClasses G))) := (Finset.univ.filter fun j => A j c ≠ 0).card
  have hIpos (c : Fin (Nat.card (ConjClasses G))) : 1 ≤ I c := by
    obtain ⟨j, hj⟩ := hcov c
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  have hdouble : ∑ c, I c = ∑ j, (S j).card := by
    simp only [I, S, Finset.card_filter]
    exact Finset.sum_comm
  have hsumI : ∑ c, I c = Nat.card (ConjClasses G) := by
    have h1 : Nat.card (ConjClasses G) ≤ ∑ c, I c := by
      calc Nat.card (ConjClasses G) = ∑ _c : Fin (Nat.card (ConjClasses G)), 1 := by simp
        _ ≤ ∑ c, I c := Finset.sum_le_sum fun c _ => hIpos c
    have h2 : ∑ c, I c ≤ Nat.card (ConjClasses G) :=
      calc ∑ c, I c = ∑ j, (S j).card := hdouble
        _ ≤ ∑ j, n j := Finset.sum_le_sum fun j _ => hS j
        _ = Nat.card (ConjClasses G) := hk.symm
    omega
  have hI1 (c : Fin (Nat.card (ConjClasses G))) : I c = 1 := by
    have h := Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := fun _ => 1) (g := I)
      (fun c _ => hIpos c)
    have hs : ∑ _c : Fin (Nat.card (ConjClasses G)), 1 = ∑ c, I c := by simp [hsumI]
    exact ((h.mp hs) c (Finset.mem_univ c)).symm
  have hSn (j : Fin m) : (S j).card = n j := by
    have h := Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := fun j => (S j).card) (g := n)
      (fun j _ => hS j)
    have hs : ∑ j, (S j).card = ∑ j, n j := hdouble.symm.trans (hsumI.trans hk)
    exact (h.mp hs) j (Finset.mem_univ j)
  -- the row of each column
  have hex (c : Fin (Nat.card (ConjClasses G))) := hcov c
  choose σ hσ using hex
  have hσu (c : Fin (Nat.card (ConjClasses G))) (j : Fin m) (hj : A j c ≠ 0) : σ c = j := by
    by_contra hne
    have h2 : 2 ≤ I c := by
      apply Finset.one_lt_card.mpr
      exact ⟨σ c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ c⟩, j,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, hne⟩
    have := hI1 c
    omega
  have hδc (c : Fin (Nat.card (ConjClasses G))) : (δ c : ℤ) = d (σ c) * A (σ c) c := by
    rw [hδ c, Finset.sum_eq_single (σ c) (fun j _ hj => by
      by_cases h : A j c = 0
      · rw [h, mul_zero]
      · exact absurd (hσu c j h).symm hj) (by simp)]
  have hsq1 (j : Fin m) (c : Fin (Nat.card (ConjClasses G))) (hc : A j c ≠ 0) :
      A j c * A j c = 1 := by
    have h := hA j j
    rw [ite_eq_left rfl] at h
    have hsplit : ∑ c', A j c' * A j c' = ∑ c' ∈ S j, A j c' * A j c' := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun c' _ => by
        split_ifs with h'
        · rfl
        · push Not at h'
          rw [h', mul_zero]
    rw [hsplit] at h
    have hge : ∀ c' ∈ S j, 1 ≤ A j c' * A j c' := fun c' hc' => by
      have := (Finset.mem_filter.mp hc').2
      have : 0 < A j c' * A j c' := mul_self_pos.mpr this
      omega
    have heq := (Finset.sum_eq_sum_iff_of_le hge).mp (by
      rw [h, Finset.sum_const, nsmul_eq_mul, mul_one, hSn])
    exact ((heq c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩))).symm
  have hdσ (c : Fin (Nat.card (ConjClasses G))) : δ c = d (σ c) := by
    have h := hδc c
    have h1 := hsq1 (σ c) c (hσ c)
    have hd := hδpos c
    have hdj : (0 : ℤ) ≤ d (σ c) := Int.natCast_nonneg _
    have hfac : (A (σ c) c - 1) * (A (σ c) c + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp hfac with h2 | h2
    · have : A (σ c) c = 1 := by linarith
      rw [this, mul_one] at h
      exact_mod_cast h
    · have : A (σ c) c = -1 := by linarith
      rw [this] at h
      have : (0 : ℤ) < δ c := by exact_mod_cast hd
      nlinarith
  have hfiber (j : Fin m) : (Finset.univ.filter fun c => σ c = j).card = n j := by
    rw [← hSn j]
    congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
    constructor
    · rintro rfl
      exact hσ c
    · exact hσu c j
  have hD : Multiset.map δ Finset.univ.val = ∑ j, Multiset.replicate (n j) (d j) := by
    have : Multiset.map δ Finset.univ.val = Multiset.map (fun c => d (σ c)) Finset.univ.val :=
      Multiset.map_congr rfl fun c _ => hdσ c
    rw [this, multiset_map_comp_eq_sum_replicate]
    exact Finset.sum_congr rfl fun j _ => by rw [hfiber]
  have hc := CharacterData.of_isCompleteMatrixFamily hρ
  rw [hD] at hc
  rwa [hk] at hc

/-- The criterion `CharacterData.of_virtual_card` with the sums over the group given by class sums,
the values of the sources in a ring `R` embedded in the real numbers, and the number of conjugacy
classes known: `V_{jc} = ∑_t a_{jt} v_{tc}` with `∑_c n_c V_{ic} V_{jc} = e_i |G| δ_{ij}`,
`V_{j c_0} = e_j d_j`, `∑ e_j d_j² = |G|`, and `∑ e_j` conjugacy classes. -/
theorem CharacterData.of_table_card {R : Type*} [CommRing R] (ι : R →+* ℂ)
    (hreal : ∀ x, star (ι x) = ι x) (src : Fin T → CharSource G) {k : ℕ} (rep : Fin k → G)
    (n : Fin k → ℕ)
    (hclass : ∀ f : G → ℂ, (∀ g x, f (x * g * x⁻¹) = f g) → ∑ g, f g = ∑ c, (n c : ℂ) * f (rep c))
    (val : Fin T → Fin k → R) (hval : ∀ t c, (src t).character (rep c) = ι (val t c))
    (a : Fin m → Fin T → ℤ) (V : Fin m → Fin k → R)
    (hV : ∀ j c, V j c = ∑ t, (a j t : R) * val t c) (e : Fin m → ℕ)
    (hgram : ∀ i j, ∑ c, (n c : R) * (V i c * V j c) =
      if i = j then (e i : R) * (Fintype.card G : R) else 0)
    (c0 : Fin k) (hc0 : rep c0 = 1) (d : Fin m → ℕ) (hdeg : ∀ j, V j c0 = (e j : R) * d j)
    (hsum : ∑ j, e j * d j ^ 2 = Fintype.card G) (hk : Nat.card (ConjClasses G) = ∑ j, e j) :
    CharacterData G (∑ j, e j) (∑ j, Multiset.replicate (e j) (d j)) := by
  have hψ (j : Fin m) (c : Fin k) : virtualCharacter src a j (rep c) = ι (V j c) := by
    simp only [virtualCharacter, hval, hV, map_sum, map_mul, map_intCast]
  refine CharacterData.of_virtual_card src a e d (fun i j => ?_) (fun j => ?_) hsum hk
  · rw [hclass _ (fun g x => by simp only [virtualCharacter, CharSource.character_conj])]
    simp only [hψ, hreal]
    have h := congrArg ι (hgram i j)
    simp only [map_sum, map_mul, map_natCast] at h
    rw [h]
    split_ifs <;> simp
  · rw [← hc0, hψ, hdeg, map_mul, map_natCast, map_natCast]

end OpenTanuki.RepresentationTheory
