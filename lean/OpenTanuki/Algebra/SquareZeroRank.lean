import OpenTanuki.Algebra.RadicalRank
import OpenTanuki.Bilinear.WRank

/-! A lower bound for the multiplication rank from an ideal of square zero.

Let `I` be a two-sided ideal of a finite-dimensional algebra `A` and `M` a subspace with
`I I = M I = I M = 0` and `M M ⊆ I`, such as `I := m²` and `M := m` in a local algebra with
`m³ = 0`. Then the rank of `A` is at least `2 dim I + dim (A ⧸ I) + R(μ)`, where `μ : M × M → A`
is the restriction of the multiplication.

The proof kills `2 dim I` products as in the bound for quotients by nilpotent ideals. The
surviving products compute `ι₁ x * ι₂ y` for two linear sections `ι₁, ι₂` of `A → A ⧸ I`. Their
outputs span `A` modulo `I`, so `dim (A ⧸ I)` of them form a basis modulo `I`; the projection onto
`I` along these outputs removes them, and on `M × M`, where the product lies in `I` and does not
depend on the sections, the remaining products compute `μ`. -/

namespace OpenTanuki

open Finset Module

variable (F : Type*) [Field F] {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A]

/-- Killing `2 dim I` products of a rank decomposition of the multiplication leaves a decomposition
of `(x, y) ↦ ι₁ x * ι₂ y` for two linear sections `ι₁, ι₂` of the quotient map by a two-sided
ideal `I` of nilpotent elements. -/
theorem exists_sections_bilinearRank_add_two_finrank_le (I : Ideal A) [I.IsTwoSided]
    (hI : ∀ z ∈ I, IsNilpotent z) :
    ∃ ι₁ ι₂ : A ⧸ I →ₗ[F] A, (∀ x, Ideal.Quotient.mkₐ F I (ι₁ x) = x) ∧
      (∀ x, Ideal.Quotient.mkₐ F I (ι₂ x) = x) ∧
      bilinearRank ((LinearMap.mul F A).compl₁₂ ι₁ ι₂) + 2 * finrank F (I.restrictScalars F) ≤
        algebraRank F A := by
  classical
  let r := algebraRank F A
  let J := I.restrictScalars F
  let q := Ideal.Quotient.mkₐ F I
  have hq (z : J) : q z = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr z.2
  have hsurj : Function.Surjective q.toLinearMap := Ideal.Quotient.mkₐ_surjective F I
  obtain ⟨sectionMap, hsection⟩ := q.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hsurj)
  have hsec (x : A ⧸ I) : q (sectionMap x) = x := LinearMap.congr_fun hsection x
  obtain ⟨a, b, c, h⟩ := exists_bilinearRank_sum (LinearMap.mul F A)
  change ∀ x y, x * y = ∑ i : Fin r, (a i x * b i y) • c i at h
  obtain ⟨s, _, hs, es, hes⟩ := exists_eval_basis_in (univ : Finset (Fin r))
    (fun i => (a i).comp J.subtype) (by
      intro z hz
      apply Subtype.ext
      have hz' := h (z : A) 1
      have hs' : (∑ i : Fin r, (a i (z : A) * b i 1) • c i) = 0 :=
        sum_eq_zero fun i hi => by rw [show a i (z : A) = 0 from hz i hi, zero_mul, zero_smul]
      rwa [mul_one, hs'] at hz')
  obtain ⟨p, hp⟩ := exists_substitution_of_eval_basis J a es hes
  let u : A := 1 - (p 1 : A)
  have hu : IsUnit u := (hI _ (p 1).2).isUnit_one_sub
  obtain ⟨t, ht, htcard, et, het⟩ := exists_eval_basis_in sᶜ
    (fun i => (b i).comp J.subtype) (by
      intro z hz
      have he : u * (z : A) = 0 := by
        rw [h, sum_eq_zero]
        intro i _
        by_cases hi : i ∈ s
        · rw [show a i u = 0 from hp 1 ⟨i, hi⟩, zero_mul, zero_smul]
        · rw [show b i (z : A) = 0 from hz i (mem_compl.mpr hi), mul_zero, zero_smul]
      obtain ⟨v, hv⟩ := hu
      apply Subtype.ext
      have hzero := congrArg (fun w : A => (↑v⁻¹ : A) * w) he
      change (↑v⁻¹ : A) * (u * (z : A)) = (↑v⁻¹ : A) * 0 at hzero
      rwa [← hv, ← mul_assoc, Units.inv_mul, one_mul, mul_zero] at hzero)
  obtain ⟨p', hp'⟩ := exists_substitution_of_eval_basis J b et het
  let ι₁ : A ⧸ I →ₗ[F] A := sectionMap - J.subtype.comp (p.comp sectionMap)
  let ι₂ : A ⧸ I →ₗ[F] A := sectionMap - J.subtype.comp (p'.comp sectionMap)
  have hq₁ (x : A ⧸ I) : q (ι₁ x) = x := by
    change q (sectionMap x - (p (sectionMap x) : A)) = x
    rw [map_sub, hsec, hq, sub_zero]
  have hq₂ (x : A ⧸ I) : q (ι₂ x) = x := by
    change q (sectionMap x - (p' (sectionMap x) : A)) = x
    rw [map_sub, hsec, hq, sub_zero]
  let w := (s ∪ t)ᶜ
  have hkill (i : Fin r) (hi : i ∉ w) (x y : A ⧸ I) : a i (ι₁ x) * b i (ι₂ y) = 0 := by
    have hi' : i ∈ s ∪ t := Classical.byContradiction fun hni => hi (mem_compl.mpr hni)
    rcases mem_union.mp hi' with h | h
    · rw [show a i (ι₁ x) = 0 from hp (sectionMap x) ⟨i, h⟩, zero_mul]
    · rw [show b i (ι₂ y) = 0 from hp' (sectionMap y) ⟨i, h⟩, mul_zero]
  have hrank : bilinearRank ((LinearMap.mul F A).compl₁₂ ι₁ ι₂) ≤ w.card := by
    apply bilinearRank_le_of_sum w (fun i => (a i).comp ι₁) (fun i => (b i).comp ι₂) c
    intro x y
    change ι₁ x * ι₂ y = ∑ i ∈ w, (a i (ι₁ x) * b i (ι₂ y)) • c i
    rw [h]
    symm
    exact sum_subset (subset_univ w) fun i _ hi => by rw [hkill i hi, zero_smul]
  have hst : Disjoint s t := disjoint_left.mpr fun _ hi hj => (mem_compl.mp (ht hj)) hi
  have hcard : w.card + (s.card + t.card) = r := by
    rw [← card_union_of_disjoint hst]
    simp only [w, card_compl_add_card, Fintype.card_fin]
  refine ⟨ι₁, ι₂, hq₁, hq₂, ?_⟩
  change bilinearRank ((LinearMap.mul F A).compl₁₂ ι₁ ι₂) + 2 * finrank F J ≤ r
  omega

/-- For two linear sections `ι₁, ι₂` of the quotient map by a two-sided ideal `I`, and a subspace
`M` with `I I = M I = I M = 0` and `M M ⊆ I`, the map `(x, y) ↦ ι₁ x * ι₂ y` has rank at least
`dim (A ⧸ I)` plus the rank of the multiplication `M × M → A`. -/
theorem bilinearRank_mul_add_finrank_quotient_le (I : Ideal A) [I.IsTwoSided]
    (M : Submodule F A) (hII : ∀ z ∈ I, ∀ z' ∈ I, z * z' = 0)
    (hMI : ∀ x ∈ M, ∀ z ∈ I, x * z = 0) (hIM : ∀ z ∈ I, ∀ x ∈ M, z * x = 0)
    (hMM : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ I) (ι₁ ι₂ : A ⧸ I →ₗ[F] A)
    (h₁ : ∀ x, Ideal.Quotient.mkₐ F I (ι₁ x) = x) (h₂ : ∀ x, Ideal.Quotient.mkₐ F I (ι₂ x) = x) :
    bilinearRank ((LinearMap.mul F A).compl₁₂ M.subtype M.subtype) + finrank F (A ⧸ I) ≤
      bilinearRank ((LinearMap.mul F A).compl₁₂ ι₁ ι₂) := by
  classical
  let q := Ideal.Quotient.mkₐ F I
  let k := bilinearRank ((LinearMap.mul F A).compl₁₂ ι₁ ι₂)
  obtain ⟨α, β, c, hΦ⟩ := exists_bilinearRank_sum ((LinearMap.mul F A).compl₁₂ ι₁ ι₂)
  change ∀ x y, ι₁ x * ι₂ y = ∑ i : Fin k, (α i x * β i y) • c i at hΦ
  have hspan : Submodule.span F ((fun i => q (c i)) '' ((univ : Finset (Fin k)) : Set (Fin k))) =
      ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = q (ι₁ x * ι₂ 1) := by rw [map_mul, h₁, h₂, mul_one]
    rw [hx, hΦ, map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [show q ((α i x * β i 1) • c i) = (α i x * β i 1) • q (c i) from
        q.toLinearMap.map_smul _ _]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, by simp, rfl⟩)
  obtain ⟨u, -, bas, hbas⟩ := exists_basis_in (univ : Finset (Fin k)) (fun i => q (c i)) hspan
  let σ : A ⧸ I →ₗ[F] A := bas.constr F (fun i : u => c i)
  have hσ (i : u) : σ (q (c i)) = c i := by
    rw [← hbas i]
    exact bas.constr_basis F _ i
  let π : A →ₗ[F] A := LinearMap.id - σ.comp q.toLinearMap
  have hπc (i : Fin k) (hi : i ∈ u) : π (c i) = 0 := by
    change c i - σ (q (c i)) = 0
    rw [hσ ⟨i, hi⟩, sub_self]
  have hπI (z : A) (hz : z ∈ I) : π z = z := by
    change z - σ (q z) = z
    rw [show q z = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hz, map_zero, sub_zero]
  have hlift (ι : A ⧸ I →ₗ[F] A) (hι : ∀ x, q (ι x) = x) (x : A) : ι (q x) - x ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (ι (q x) - x) = 0
    rw [map_sub, hι, sub_self]
  have hprod (x y : M) : (x : A) * y = ι₁ (q x) * ι₂ (q y) := by
    have hz₁ := hlift ι₁ h₁ x
    have hz₂ := hlift ι₂ h₂ y
    have e₁ : ι₁ (q x) = x + (ι₁ (q x) - x) := (add_sub_cancel _ _).symm
    have e₂ : ι₂ (q y) = y + (ι₂ (q y) - y) := (add_sub_cancel _ _).symm
    rw [e₁, e₂, add_mul, mul_add, mul_add, hMI x x.2 _ hz₂, hIM _ hz₁ y y.2, hII _ hz₁ _ hz₂,
      add_zero, add_zero, add_zero]
  have hrank : bilinearRank ((LinearMap.mul F A).compl₁₂ M.subtype M.subtype) ≤ uᶜ.card := by
    apply bilinearRank_le_of_sum uᶜ (fun i => (α i).comp (q.toLinearMap.comp M.subtype))
      (fun i => (β i).comp (q.toLinearMap.comp M.subtype)) (fun i => π (c i))
    intro x y
    change (x : A) * y = ∑ i ∈ uᶜ, (α i (q x) * β i (q y)) • π (c i)
    rw [← hπI _ (hMM x x.2 y y.2), hprod, hΦ, map_sum]
    simp only [LinearMap.map_smul]
    symm
    refine sum_subset (subset_univ uᶜ) fun i _ hi => ?_
    rw [hπc i (by simpa using hi), smul_zero]
  have hcard : finrank F (A ⧸ I) = u.card := by
    rw [finrank_eq_card_basis bas, Fintype.card_coe]
  have hk : uᶜ.card + u.card = k := by
    rw [card_compl_add_card, Fintype.card_fin]
  omega

/-- If `I` is a two-sided ideal and `M` a subspace with `I I = M I = I M = 0` and `M M ⊆ I`, the
multiplication rank of `A` is at least `2 dim I + dim (A ⧸ I) + R(μ)`, where `μ : M × M → A` is the
restriction of the multiplication. -/
theorem algebraRank_ge_of_mul_eq_zero (I : Ideal A) [I.IsTwoSided] (M : Submodule F A)
    (hII : ∀ z ∈ I, ∀ z' ∈ I, z * z' = 0) (hMI : ∀ x ∈ M, ∀ z ∈ I, x * z = 0)
    (hIM : ∀ z ∈ I, ∀ x ∈ M, z * x = 0) (hMM : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ I) :
    2 * finrank F (I.restrictScalars F) + finrank F (A ⧸ I) +
        bilinearRank ((LinearMap.mul F A).compl₁₂ M.subtype M.subtype) ≤ algebraRank F A := by
  have hI (z : A) (hz : z ∈ I) : IsNilpotent z := ⟨2, by rw [pow_two]; exact hII z hz z hz⟩
  obtain ⟨ι₁, ι₂, h₁, h₂, hr⟩ := exists_sections_bilinearRank_add_two_finrank_le F I hI
  have := bilinearRank_mul_add_finrank_quotient_le F I M hII hMI hIM hMM ι₁ ι₂ h₁ h₂
  omega

/-- If moreover the multiplication `M × M → A` has rank at least `dim (A ⧸ I)`, then `A` has rank
at least twice its dimension. -/
theorem two_mul_finrank_le_algebraRank_of_mul_eq_zero (I : Ideal A) [I.IsTwoSided]
    (M : Submodule F A) (hII : ∀ z ∈ I, ∀ z' ∈ I, z * z' = 0)
    (hMI : ∀ x ∈ M, ∀ z ∈ I, x * z = 0) (hIM : ∀ z ∈ I, ∀ x ∈ M, z * x = 0)
    (hMM : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ I)
    (h : finrank F (A ⧸ I) ≤ bilinearRank ((LinearMap.mul F A).compl₁₂ M.subtype M.subtype)) :
    2 * finrank F A ≤ algebraRank F A := by
  have hb := algebraRank_ge_of_mul_eq_zero F I M hII hMI hIM hMM
  have hd : finrank F (A ⧸ I) + finrank F (I.restrictScalars F) = finrank F A :=
    (I.restrictScalars F).finrank_quotient_add_finrank
  omega

/-! ### Working modulo a smaller subspace

The conditions may hold only modulo a subspace `I₀ ⊆ I`, such as `I₀ = m³` for `I = m²` in a local
algebra with `m³ ≠ 0`; then the bound holds for the multiplication `M × M → A` followed by any linear
map `ℓ` that kills `I₀`. -/

/-- The bound for the sections, with the conditions holding modulo a subspace `I₀ ⊆ I` and the
multiplication `M × M → A` followed by a linear map `ℓ` that vanishes on `I₀`. -/
theorem bilinearRank_mul_compr₂_add_finrank_quotient_le (I : Ideal A) [I.IsTwoSided]
    (I₀ : Submodule F A) (hI₀ : ∀ z ∈ I₀, z ∈ I) (M : Submodule F A)
    (hII : ∀ z ∈ I, ∀ z' ∈ I, z * z' ∈ I₀) (hMI : ∀ x ∈ M, ∀ z ∈ I, x * z ∈ I₀)
    (hIM : ∀ z ∈ I, ∀ x ∈ M, z * x ∈ I₀) (hMM : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ I)
    {W : Type*} [AddCommGroup W] [Module F W] [Module.Finite F W] (ℓ : A →ₗ[F] W)
    (hℓ : ∀ z ∈ I₀, ℓ z = 0) (ι₁ ι₂ : A ⧸ I →ₗ[F] A)
    (h₁ : ∀ x, Ideal.Quotient.mkₐ F I (ι₁ x) = x) (h₂ : ∀ x, Ideal.Quotient.mkₐ F I (ι₂ x) = x) :
    bilinearRank (((LinearMap.mul F A).compl₁₂ M.subtype M.subtype).compr₂ ℓ) +
        finrank F (A ⧸ I) ≤
      bilinearRank ((LinearMap.mul F A).compl₁₂ ι₁ ι₂) := by
  classical
  let q := Ideal.Quotient.mkₐ F I
  let k := bilinearRank ((LinearMap.mul F A).compl₁₂ ι₁ ι₂)
  obtain ⟨α, β, c, hΦ⟩ := exists_bilinearRank_sum ((LinearMap.mul F A).compl₁₂ ι₁ ι₂)
  change ∀ x y, ι₁ x * ι₂ y = ∑ i : Fin k, (α i x * β i y) • c i at hΦ
  have hspan : Submodule.span F ((fun i => q (c i)) '' ((univ : Finset (Fin k)) : Set (Fin k))) =
      ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = q (ι₁ x * ι₂ 1) := by rw [map_mul, h₁, h₂, mul_one]
    rw [hx, hΦ, map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [show q ((α i x * β i 1) • c i) = (α i x * β i 1) • q (c i) from
        q.toLinearMap.map_smul _ _]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, by simp, rfl⟩)
  obtain ⟨u, -, bas, hbas⟩ := exists_basis_in (univ : Finset (Fin k)) (fun i => q (c i)) hspan
  let σ : A ⧸ I →ₗ[F] A := bas.constr F (fun i : u => c i)
  have hσ (i : u) : σ (q (c i)) = c i := by
    rw [← hbas i]
    exact bas.constr_basis F _ i
  let π : A →ₗ[F] A := LinearMap.id - σ.comp q.toLinearMap
  have hπc (i : Fin k) (hi : i ∈ u) : π (c i) = 0 := by
    change c i - σ (q (c i)) = 0
    rw [hσ ⟨i, hi⟩, sub_self]
  have hπI (z : A) (hz : z ∈ I) : π z = z := by
    change z - σ (q z) = z
    rw [show q z = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hz, map_zero, sub_zero]
  have hlift (ι : A ⧸ I →ₗ[F] A) (hι : ∀ x, q (ι x) = x) (x : A) : ι (q x) - x ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (ι (q x) - x) = 0
    rw [map_sub, hι, sub_self]
  have hprod (x y : M) : ℓ ((x : A) * y) = ℓ (π (ι₁ (q x) * ι₂ (q y))) := by
    have hz₁ := hlift ι₁ h₁ x
    have hz₂ := hlift ι₂ h₂ y
    have e₁ : ι₁ (q x) = x + (ι₁ (q x) - x) := (add_sub_cancel _ _).symm
    have e₂ : ι₂ (q y) = y + (ι₂ (q y) - y) := (add_sub_cancel _ _).symm
    have ht0 : (x : A) * (ι₂ (q y) - y) + (ι₁ (q x) - x) * y +
        (ι₁ (q x) - x) * (ι₂ (q y) - y) ∈ I₀ :=
      add_mem (add_mem (hMI x x.2 _ hz₂) (hIM _ hz₁ y y.2)) (hII _ hz₁ _ hz₂)
    have ht : ι₁ (q x) * ι₂ (q y) = (x : A) * y + ((x : A) * (ι₂ (q y) - y) +
        (ι₁ (q x) - x) * y + (ι₁ (q x) - x) * (ι₂ (q y) - y)) := by
      conv_lhs => rw [e₁, e₂]
      rw [add_mul, mul_add, mul_add]
      abel
    rw [ht, map_add, hπI _ (hMM x x.2 y y.2), hπI _ (hI₀ _ ht0), map_add, hℓ _ ht0, add_zero]
  have hrank : bilinearRank (((LinearMap.mul F A).compl₁₂ M.subtype M.subtype).compr₂ ℓ) ≤
      uᶜ.card := by
    apply bilinearRank_le_of_sum uᶜ (fun i => (α i).comp (q.toLinearMap.comp M.subtype))
      (fun i => (β i).comp (q.toLinearMap.comp M.subtype)) (fun i => ℓ (π (c i)))
    intro x y
    change ℓ ((x : A) * y) = ∑ i ∈ uᶜ, (α i (q x) * β i (q y)) • ℓ (π (c i))
    rw [hprod, hΦ, map_sum, map_sum]
    simp only [LinearMap.map_smul]
    symm
    refine sum_subset (subset_univ uᶜ) fun i _ hi => ?_
    rw [hπc i (by simpa using hi), map_zero, smul_zero]
  have hcard : finrank F (A ⧸ I) = u.card := by
    rw [finrank_eq_card_basis bas, Fintype.card_coe]
  have hk : uᶜ.card + u.card = k := by
    rw [card_compl_add_card, Fintype.card_fin]
  omega

/-- If `I` is a two-sided ideal of nilpotent elements, `I₀ ⊆ I` a subspace and `M` a subspace with
`I I, M I, I M ⊆ I₀` and `M M ⊆ I`, and `ℓ` a linear map vanishing on `I₀`, the multiplication rank
of `A` is at least `2 dim I + dim (A ⧸ I) + R(ℓ ∘ μ)`, where `μ : M × M → A` is the restriction of
the multiplication. -/
theorem algebraRank_ge_of_mul_mem (I : Ideal A) [I.IsTwoSided] (hI : ∀ z ∈ I, IsNilpotent z)
    (I₀ : Submodule F A) (hI₀ : ∀ z ∈ I₀, z ∈ I) (M : Submodule F A)
    (hII : ∀ z ∈ I, ∀ z' ∈ I, z * z' ∈ I₀) (hMI : ∀ x ∈ M, ∀ z ∈ I, x * z ∈ I₀)
    (hIM : ∀ z ∈ I, ∀ x ∈ M, z * x ∈ I₀) (hMM : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ I)
    {W : Type*} [AddCommGroup W] [Module F W] [Module.Finite F W] (ℓ : A →ₗ[F] W)
    (hℓ : ∀ z ∈ I₀, ℓ z = 0) :
    2 * finrank F (I.restrictScalars F) + finrank F (A ⧸ I) +
        bilinearRank (((LinearMap.mul F A).compl₁₂ M.subtype M.subtype).compr₂ ℓ) ≤
      algebraRank F A := by
  obtain ⟨ι₁, ι₂, h₁, h₂, hr⟩ := exists_sections_bilinearRank_add_two_finrank_le F I hI
  have := bilinearRank_mul_compr₂_add_finrank_quotient_le F I I₀ hI₀ M hII hMI hIM hMM ℓ hℓ
    ι₁ ι₂ h₁ h₂
  omega

/-- The bound `2 dim A` from two elements `x, y ∈ M` and two linear forms `φ, ψ` vanishing on `I₀`
with `φ(x x) = 0`, `φ(x y) = φ(y x) = 1`, `ψ(x x) = ψ(x y) = ψ(y x) = 0`, `ψ(y y) = 1`, when
`A ⧸ I` has dimension at most three: the restricted multiplication then contains the pair of forms
`(u₁v₂ + u₂v₁, u₂v₂)`, which needs three products. This applies to `F[x,y]/(x², xy², y³)` with
`I = (xy, y²)`, `I₀ = 0`, `M = span {x, y}`, and to every local algebra with this quotient by
`m³`. -/
theorem two_mul_finrank_le_algebraRank_of_forms (I : Ideal A) [I.IsTwoSided]
    (hI : ∀ z ∈ I, IsNilpotent z) (I₀ : Submodule F A) (hI₀ : ∀ z ∈ I₀, z ∈ I)
    (M : Submodule F A)
    (hII : ∀ z ∈ I, ∀ z' ∈ I, z * z' ∈ I₀) (hMI : ∀ x ∈ M, ∀ z ∈ I, x * z ∈ I₀)
    (hIM : ∀ z ∈ I, ∀ x ∈ M, z * x ∈ I₀) (hMM : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ I)
    (hdim : finrank F (A ⧸ I) ≤ 3) {x y : A} (hx : x ∈ M) (hy : y ∈ M) (φ ψ : A →ₗ[F] F)
    (hφ : ∀ z ∈ I₀, φ z = 0) (hψ : ∀ z ∈ I₀, ψ z = 0)
    (h1 : φ (x * x) = 0) (h2 : φ (x * y) = 1) (h3 : φ (y * x) = 1)
    (h5 : ψ (x * x) = 0) (h6 : ψ (x * y) = 0) (h7 : ψ (y * x) = 0) (h8 : ψ (y * y) = 1) :
    2 * finrank F A ≤ algebraRank F A := by
  have hb := algebraRank_ge_of_mul_mem F I hI I₀ hI₀ M hII hMI hIM hMM (φ.prod ψ)
    (fun z hz => by simp [hφ z hz, hψ z hz])
  have h3' := three_le_bilinearRank_of_forms
    (((LinearMap.mul F A).compl₁₂ M.subtype M.subtype).compr₂ (φ.prod ψ))
    ⟨x, hx⟩ ⟨y, hy⟩ ⟨x, hx⟩ ⟨y, hy⟩ (LinearMap.fst F F F) (LinearMap.snd F F F) h1 h2 h3 h5 h6 h7 h8
  have hd : finrank F (A ⧸ I) + finrank F (I.restrictScalars F) = finrank F A :=
    (I.restrictScalars F).finrank_quotient_add_finrank
  omega

/-- The bound of `two_mul_finrank_le_algebraRank_of_forms` with `I` given as a subspace `J`
closed under multiplication by `A` on both sides, and `dim A ≤ dim J + 3` in place of
`dim (A ⧸ I) ≤ 3`. -/
theorem two_mul_finrank_le_algebraRank_of_forms_of_submodule (J I₀ M : Submodule F A)
    (hJl : ∀ a z, z ∈ J → a * z ∈ J) (hJr : ∀ a z, z ∈ J → z * a ∈ J)
    (hnil : ∀ z ∈ J, IsNilpotent z) (hI₀ : I₀ ≤ J)
    (hJJ : ∀ z ∈ J, ∀ z' ∈ J, z * z' ∈ I₀) (hMJ : ∀ x ∈ M, ∀ z ∈ J, x * z ∈ I₀)
    (hJM : ∀ z ∈ J, ∀ x ∈ M, z * x ∈ I₀) (hMM : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ J)
    (hdim : finrank F A ≤ finrank F J + 3) {x y : A} (hx : x ∈ M) (hy : y ∈ M)
    (φ ψ : A →ₗ[F] F) (hφ : ∀ z ∈ I₀, φ z = 0) (hψ : ∀ z ∈ I₀, ψ z = 0)
    (h1 : φ (x * x) = 0) (h2 : φ (x * y) = 1) (h3 : φ (y * x) = 1)
    (h5 : ψ (x * x) = 0) (h6 : ψ (x * y) = 0) (h7 : ψ (y * x) = 0) (h8 : ψ (y * y) = 1) :
    2 * finrank F A ≤ algebraRank F A := by
  let I : Ideal A :=
    { carrier := J
      add_mem' := J.add_mem
      zero_mem' := J.zero_mem
      smul_mem' := fun a z hz => hJl a z hz }
  have hmem (z : A) : z ∈ I ↔ z ∈ J := Iff.rfl
  have : I.IsTwoSided := ⟨fun b ha => hJr b _ ha⟩
  have hIJ : I.restrictScalars F = J := Submodule.ext fun z => Iff.rfl
  have hd : finrank F (A ⧸ I) + finrank F (I.restrictScalars F) = finrank F A :=
    (I.restrictScalars F).finrank_quotient_add_finrank
  rw [hIJ] at hd
  exact two_mul_finrank_le_algebraRank_of_forms F I (fun z hz => hnil z hz) I₀
    (fun z hz => hI₀ hz) M hJJ hMJ hJM hMM (by omega) hx hy φ ψ hφ hψ h1 h2 h3 h5 h6 h7 h8

end OpenTanuki
