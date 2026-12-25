import OpenTanuki.Tensor.AdditivitySeven

/-! Additivity of the tensor rank for a summand of rank eight. Write `T ⊕ T'` for the direct sum of
two tensors, `R` for the tensor rank, and `ρ₁`, `ρ₂`, `ρ₃` for the ranks of the three flattenings of
`T'`. Additivity `R(T ⊕ T') = R(T) + R(T')` is known when `R(T') ≤ ρᵢ + 3` for one mode `i`. This
module proves it when `R(T') ≤ ρᵢ + 4` for one mode, and whenever one of the two summands has rank
at most eight, over every field. The argument follows Theorem 3 of a preprint of Pullagurla, Zenodo
10.5281/zenodo.25571820. The consequence for a summand of rank at most eight over every field is
Theorem 9 of the companion preprint, Zenodo 10.5281/zenodo.25586963, and Li states it over the real
and complex numbers (arXiv 2611.04502).

The first part bounds tensors whose second and third flattenings are small. If `ρ₂, ρ₃ ≤ 3`, then
`R ≤ ρ₁ + 3`; in terms of matrix spaces, every space `U` of `3 × 3` matrices lies in a space of
dimension at most `dim U + 3` spanned by matrices of rank one. The new cases are four and five
slices. Five slices lie in a hyperplane, and every hyperplane of the `3 × 3` matrices is spanned by
eight explicit matrices of rank one. For four slices, some nonzero combination `S` of the slices
satisfies `S k = 0` for a nonzero vector `k`, and then `h S = 0` for a nonzero vector `h`. On the
slices, the linear map `X ↦ (h X, X k)` has rank at most three. If some slice has `h X k ≠ 0`, three
matrices of rank one reproduce the images of all slices, so the slices lie in their span plus the
matrices `Z` with `h Z = 0` and `Z k = 0`. Four such matrices `Z` form a tensor of rank at most
four, which gives `R ≤ 3 + 4`. If every `h X k` vanishes, a combination `X` with `h X = 0` and
`X k ≠ 0` supplies a second kernel vector `k'`. Then either the same clearing works with `k'`, or
every row vector `h X` lies on one line, and one matrix of rank one plus a tensor whose second
flattening has rank two give `R ≤ 1 + 6`. Without such a combination the map has rank at most two,
and the clearing works once more. This case analysis is not the one of Pullagurla's companion
preprint (Zenodo 10.5281/zenodo.25586963, Theorem 6 with Lemmas 5c and 5d). The bounds for `2 × 2`
and `2 × 3` matrix spaces follow from known format bounds.

The second part fixes a decomposition of `T ⊕ T'` of length `r` with terms `a t ⊗ b t ⊗ c t`. Let
`E` be the span of the second-block parts of the vectors `a t` over the terms whose vector `b t`
meets the first block, and let `G` be the span of the second-block parts of the vectors `b t` over
the terms whose vector `a t` meets the first block. Let `S` be the span of the third-mode slices of
`T'`, and let `P` be the span of the corner matrices `a t ⊗ b t`, restricted to the second blocks,
over the terms whose vector `a t` or `b t` misses the first block. The projection inequality of
Buczyński, Postinghel and Rupniewski, restricted to the corner, bounds `R(T) + dim E` and
`R(T) + dim G` by `r` minus the dimensions of two spaces whose intersection contains `S` and whose
sum contains `S + P`. Every slice of `T'` is a combination of corner matrices, and the corner
matrices of the remaining terms lie in the space `M` of matrices with columns in `E` and rows in
`G`. Splitting the slices along `P` and a complement of `P ∩ M` in `M` gives
`R(T') + 3 ≤ dim (S + P) + dim E + dim G` when `dim E` and `dim G` are two or three, by the first
part. This is Pullagurla's inequality (12).

Suppose now that `R(T') ≤ ρ₃ + 4` and `r < R(T) + R(T')`. The one-projection theorem forces
`dim E ≥ 2` and `dim G ≥ 2`, and the corner inequalities force both to be at most three. Together
the inequalities give `R(T') ≥ ρ₃ + 5`, a contradiction. A summand of rank at most eight has a
flattening of rank at least four, or all three flattenings of rank at most three and then rank at
most six. The proofs use neither digestion lemma (Lemma 4.15 of Buczyński, Postinghel and
Rupniewski, and Lemma 6.3.3 of Rupniewski). -/

namespace OpenTanuki

open Finset Matrix

variable {m n k m' n' k' : ℕ}

section Field

variable {F : Type*} [Field F]

/-! Clearing the border of `3 × 3` slices. -/

/-- The linear map sending a `3 × 3` matrix `X` to the pair `(h X, X k)`. -/
private def borderMap (h k : Vec 3 F) : Matrix (Fin 3) (Fin 3) F →ₗ[F] Vec 3 F × Vec 3 F where
  toFun X := (h ᵥ* X, X *ᵥ k)
  map_add' X Y := by
    simp only [Matrix.vecMul_add, Matrix.add_mulVec, Prod.mk_add_mk]
  map_smul' c X := by
    simp only [Matrix.vecMul_smul, Matrix.smul_mulVec, RingHom.id_apply, Prod.smul_mk]

private theorem borderMap_apply (h k : Vec 3 F) (X : Matrix (Fin 3) (Fin 3) F) :
    borderMap h k X = (h ᵥ* X, X *ᵥ k) := rfl

private theorem mem_ker_borderMap {h k : Vec 3 F} {X : Matrix (Fin 3) (Fin 3) F} :
    X ∈ LinearMap.ker (borderMap h k) ↔ h ᵥ* X = 0 ∧ X *ᵥ k = 0 := by
  rw [LinearMap.mem_ker, borderMap_apply, Prod.mk_eq_zero]

private theorem rank_add_one_le_of_mulVec_eq_zero₈ {ι : Type*} [Fintype ι] {q : ℕ}
    (A : Matrix ι (Fin q) F) {z : Vec q F} (hz : z ≠ 0) (hAz : A *ᵥ z = 0) : A.rank + 1 ≤ q := by
  have h₁ := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have h₂ : 0 < Module.finrank F (LinearMap.ker A.mulVecLin) := by
    refine Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨z, ?_⟩, ?_⟩
    · simpa [LinearMap.mem_ker] using hAz
    · simpa using hz
  rw [Module.finrank_fin_fun] at h₁
  unfold Matrix.rank
  omega

/-- Let `Y` be a tensor of format `a × 3 × 3`, let `h` and `k` be nonzero vectors, and let `s` be a
finite set of matrices of rank at most one. If every first-mode slice of `Y` is a combination of
members of `s` plus a matrix `Z` with `h Z = 0` and `Z k = 0`, then `R(Y) ≤ |s| + 4`. -/
private theorem tensorRank_le_card_add_four {a : ℕ} (Y : Tensor a 3 3 F) (h k : Vec 3 F)
    (hh : h ≠ 0) (hk : k ≠ 0) (s : Finset (Matrix (Fin 3) (Fin 3) F))
    (hs : ∀ M ∈ s, ∃ u w : Vec 3 F, M = vecMulVec u w)
    (hY : ∀ i, Matrix.of (fun j o => Y i j o) ∈
      Submodule.span F (s : Set (Matrix (Fin 3) (Fin 3) F)) ⊔ LinearMap.ker (borderMap h k)) :
    tensorRank Y ≤ s.card + 4 := by
  classical
  choose y hy z hz hyz using fun i => Submodule.mem_sup.mp (hY i)
  have hrange : (s : Set (Matrix (Fin 3) (Fin 3) F)) =
      Set.range (fun M : s => (M : Matrix (Fin 3) (Fin 3) F)) := Subtype.range_coe.symm
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun F).mp (hrange ▸ hy i)
  choose u w huw using fun M : s => hs M M.2
  let Z : Tensor a 3 3 F := fun i j o => z i j o
  have hYZ : Y = ∑ M : s, Tensor.pure (fun i => c i M) (u M) (w M) + Z := by
    funext i j o
    have e := congrFun (congrFun (hyz i) j) o
    rw [← hc i] at e
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply] at e
    simp only [Pi.add_apply, Finset.sum_apply, Tensor.pure, Z]
    rw [← e]
    congr 1
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [huw M, vecMulVec_apply]
    ring
  have h₁ : tensorRank (∑ M : s, Tensor.pure (fun i => c i M) (u M) (w M)) ≤ s.card := by
    have := tensorRank_le_iff.mpr (hasDecomposition_of_finsetSum (Finset.univ : Finset s)
      (fun M i => c i M) u w rfl)
    simpa using this
  have hZ₂ : Z.flatSecond.rank ≤ 2 := by
    have e : Z.flatSecondᵀ *ᵥ h = 0 := by
      funext p
      have := congrFun (mem_ker_borderMap.mp (hz p.2)).1 p.1
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at this
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Tensor.flatSecond,
        Tensor.flatFirst, Tensor.cycle, Pi.zero_apply, Z]
      rw [← this]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have := rank_add_one_le_of_mulVec_eq_zero₈ _ hh e
    rw [Matrix.rank_transpose] at this
    omega
  have hZ₃ : Z.flatThird.rank ≤ 2 := by
    have e : Z.flatThirdᵀ *ᵥ k = 0 := by
      funext p
      have := congrFun (mem_ker_borderMap.mp (hz p.1)).2 p.2
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Tensor.flatThird,
        Tensor.flatFirst, Tensor.cycle, Pi.zero_apply, Z]
      exact this
    have := rank_add_one_le_of_mulVec_eq_zero₈ _ hk e
    rw [Matrix.rank_transpose] at this
    omega
  have h₂ : tensorRank Z ≤ 4 :=
    (tensorRank_le_mul_rank_flat Z).2.1.trans ((Nat.mul_le_mul hZ₂ hZ₃).trans (by norm_num))
  rw [hYZ]
  exact (tensorRank_add_le _ _).trans (by omega)

private theorem vecMulVec_mulVec₈ (u v w : Vec 3 F) : vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- A matrix `M` with `h M k ≠ 0` agrees under `borderMap h k` with the matrix of rank one
`(h M k)⁻¹ (M k) ⊗ (h M)`. -/
private theorem borderMap_clear (h k : Vec 3 F) (M : Matrix (Fin 3) (Fin 3) F)
    (hM : h ⬝ᵥ (M *ᵥ k) ≠ 0) :
    borderMap h k ((h ⬝ᵥ (M *ᵥ k))⁻¹ • vecMulVec (M *ᵥ k) (h ᵥ* M)) = borderMap h k M := by
  rw [map_smul, borderMap_apply, borderMap_apply, vecMul_vecMulVec, Prod.smul_mk]
  congr 1
  · rw [smul_smul, inv_mul_cancel₀ hM, one_smul]
  · rw [vecMulVec_mulVec₈, ← Matrix.dotProduct_mulVec, smul_smul, inv_mul_cancel₀ hM, one_smul]

/-- The clearing step. Let `Γ` be a finite family of `3 × 3` matrices, and let `h` and `k` be
vectors. Suppose that the images of the members of `Γ` under `X ↦ (h X, X k)` span a space of
dimension at most three, and that some combination `X` of the members of `Γ` has `h X k ≠ 0`. Then
three matrices of rank at most one, together with the matrices `Z` with `h Z = 0` and `Z k = 0`,
span every member of `Γ`. -/
private theorem exists_clear_of_corner {ι : Type*} [Fintype ι] (h k : Vec 3 F)
    (Γ : ι → Matrix (Fin 3) (Fin 3) F)
    (hdim : Module.finrank F (Submodule.span F (Set.range (borderMap h k ∘ Γ))) ≤ 3)
    (hX : ∃ X ∈ Submodule.span F (Set.range Γ), h ⬝ᵥ (X *ᵥ k) ≠ 0) :
    ∃ s : Finset (Matrix (Fin 3) (Fin 3) F), s.card ≤ 3 ∧
      (∀ M ∈ s, ∃ u w : Vec 3 F, M = vecMulVec u w) ∧
      ∀ i, Γ i ∈ Submodule.span F (s : Set (Matrix (Fin 3) (Fin 3) F)) ⊔
        LinearMap.ker (borderMap h k) := by
  classical
  obtain ⟨X, hXΓ, hXc⟩ := hX
  set ψ := borderMap h k with hψ
  let G : Set (Matrix (Fin 3) (Fin 3) F) :=
    {M | M ∈ Submodule.span F (Set.range Γ) ∧ h ⬝ᵥ (M *ᵥ k) ≠ 0}
  let clr : Matrix (Fin 3) (Fin 3) F → Matrix (Fin 3) (Fin 3) F :=
    fun M => (h ⬝ᵥ (M *ᵥ k))⁻¹ • vecMulVec (M *ᵥ k) (h ᵥ* M)
  have hcover : ∀ i, ψ (Γ i) ∈ Submodule.span F (ψ '' G) := by
    intro i
    have hΓi : Γ i ∈ Submodule.span F (Set.range Γ) := Submodule.subset_span ⟨i, rfl⟩
    by_cases hc : h ⬝ᵥ (Γ i *ᵥ k) = 0
    · have h1 : Γ i + X ∈ G := ⟨Submodule.add_mem _ hΓi hXΓ, by
        rwa [Matrix.add_mulVec, dotProduct_add, hc, zero_add]⟩
      have h2 : X ∈ G := ⟨hXΓ, hXc⟩
      have e : ψ (Γ i) = ψ (Γ i + X) - ψ X := by rw [map_add]; abel
      rw [e]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨_, h1, rfl⟩)
        (Submodule.subset_span ⟨_, h2, rfl⟩)
    · exact Submodule.subset_span ⟨Γ i, ⟨hΓi, hc⟩, rfl⟩
  have hle : Submodule.span F (ψ '' G) ≤ Submodule.span F (Set.range (ψ ∘ Γ)) := by
    rw [Submodule.span_le]
    rintro _ ⟨M, ⟨hM, -⟩, rfl⟩
    have : ψ M ∈ (Submodule.span F (Set.range Γ)).map ψ := Submodule.mem_map_of_mem hM
    rwa [Submodule.map_span, ← Set.range_comp] at this
  obtain ⟨b, hbG, hbspan, hbli⟩ := exists_linearIndependent F (ψ '' G)
  have : Finite b := hbli.finite_of_isNoetherian
  let _ := Fintype.ofFinite b
  have hrange : Set.range (fun y : b => (y : Vec 3 F × Vec 3 F)) = b := Subtype.range_coe_subtype
  have hcard : Fintype.card b ≤ 3 := by
    have h₁ := linearIndependent_iff_card_eq_finrank_span.mp hbli
    rw [hrange, Set.finrank, hbspan] at h₁
    have := Submodule.finrank_mono hle
    have e : Fintype.card ↑b = Fintype.card {x // x ∈ b} := rfl
    omega
  have hpre : ∀ y : b, ∃ M ∈ G, ψ M = y := fun y => hbG y.2
  choose M hMG hMψ using hpre
  refine ⟨Finset.univ.image (fun y : b => clr (M y)), ?_, ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simpa using hcard)
  · intro N hN
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hN
    exact ⟨(h ⬝ᵥ (M y *ᵥ k))⁻¹ • (M y *ᵥ k), h ᵥ* M y, by simp only [clr, smul_vecMulVec]⟩
  · intro i
    have h1 : ψ (Γ i) ∈ Submodule.span F b := by rw [hbspan]; exact hcover i
    have h2 : Submodule.span F b ≤ (Submodule.span F
        (↑(Finset.univ.image (fun y : b => clr (M y))) :
          Set (Matrix (Fin 3) (Fin 3) F))).map ψ := by
      rw [Submodule.span_le]
      intro y hy
      refine ⟨clr (M ⟨y, hy⟩), Submodule.subset_span ?_, ?_⟩
      · simp
      · simp only [clr]
        rw [hψ, borderMap_clear h k _ (hMG ⟨y, hy⟩).2, ← hψ, hMψ]
    obtain ⟨N, hN, hNψ⟩ := h2 h1
    have e : Γ i = N + (Γ i - N) := by abel
    rw [e]
    refine Submodule.add_mem_sup hN ?_
    rw [LinearMap.mem_ker, map_sub, hNψ, sub_self]

/-- Let `Y` be a tensor of format `a × 3 × 3`, let `h` be a nonzero vector, and let `k₁` and `k₂` be
linearly independent vectors with `h Yᵢ k₁ = h Yᵢ k₂ = 0` for every first-mode slice `Yᵢ`. Then the
rank of `Y` is at most seven. -/
private theorem tensorRank_le_seven_of_vecMul_two {a : ℕ} (Y : Tensor a 3 3 F) (h k₁ k₂ : Vec 3 F)
    (hh : h ≠ 0) (hli : LinearIndependent F ![k₁, k₂])
    (h₁ : ∀ i, h ⬝ᵥ (Matrix.of (fun j o => Y i j o) *ᵥ k₁) = 0)
    (h₂ : ∀ i, h ⬝ᵥ (Matrix.of (fun j o => Y i j o) *ᵥ k₂) = 0) :
    tensorRank Y ≤ 7 := by
  classical
  obtain ⟨κ, hκ⟩ : ∃ κ : Vec 3 F, h ⬝ᵥ κ = 1 := by
    obtain ⟨i, hi⟩ : ∃ i, h i ≠ 0 := by
      by_contra! H
      exact hh (funext H)
    refine ⟨(h i)⁻¹ • Pi.single i 1, ?_⟩
    rw [dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul, inv_mul_cancel₀ hi]
  -- the contraction of `Y` with `h` in the second mode
  let C : Matrix (Fin a) (Fin 3) F := fun i o => ∑ j, h j * Y i j o
  have hC : ∀ (z : Vec 3 F), (∀ i, h ⬝ᵥ (Matrix.of (fun j o => Y i j o) *ᵥ z) = 0) →
      C *ᵥ z = 0 := by
    intro z hz
    funext i
    have := hz i
    rw [Matrix.dotProduct_mulVec] at this
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMul, Matrix.of_apply, Pi.zero_apply] at this ⊢
    rw [← this]
  have hCrank : C.rank ≤ 1 := by
    have := rank_add_two_le_of_mulVec_eq_zero C hli (hC k₁ h₁) (hC k₂ h₂)
    omega
  obtain ⟨u, v, huv⟩ := exists_eq_mul_of_rank_le_one C hCrank
  let P : Tensor a 3 3 F := Tensor.pure u κ v
  let Z : Tensor a 3 3 F := fun i j o => Y i j o - κ j * C i o
  have hYZ : Y = P + Z := by
    funext i j o
    simp only [P, Z, Pi.add_apply, Tensor.pure]
    rw [huv i o]
    ring
  have hP : tensorRank P ≤ 1 := tensorRank_pure_le_one _ _ _
  have hZ₂ : Z.flatSecond.rank ≤ 2 := by
    have e : Z.flatSecondᵀ *ᵥ h = 0 := by
      funext p
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Tensor.flatSecond,
        Tensor.flatFirst, Tensor.cycle, Pi.zero_apply, Z]
      have e1 : ∑ j, (Y p.2 j p.1 - κ j * C p.2 p.1) * h j =
          C p.2 p.1 - (h ⬝ᵥ κ) * C p.2 p.1 := by
        simp only [C, dotProduct, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
        congr 1
        · exact Finset.sum_congr rfl fun j _ => by ring
        · exact Finset.sum_congr rfl fun j _ => by ring
      rw [e1, hκ, one_mul, sub_self]
    have := rank_add_one_le_of_mulVec_eq_zero₈ _ hh e
    rw [Matrix.rank_transpose] at this
    omega
  have hZ₃ : Z.flatThird.rank ≤ 3 :=
    (Matrix.rank_le_card_height _).trans (Fintype.card_fin 3).le
  have hZ : tensorRank Z ≤ 6 :=
    (tensorRank_le_mul_rank_flat Z).2.1.trans ((Nat.mul_le_mul hZ₂ hZ₃).trans (by norm_num))
  rw [hYZ]
  exact (tensorRank_add_le _ _).trans (by omega)

private theorem exists_dotProduct_eq_one₈ {β : Vec 3 F} (hβ : β ≠ 0) :
    ∃ w : Vec 3 F, β ⬝ᵥ w = 1 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, β i ≠ 0 := by
    by_contra! H
    exact hβ (funext H)
  refine ⟨(β i)⁻¹ • Pi.single i 1, ?_⟩
  rw [dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul, inv_mul_cancel₀ hi]

private theorem finrank_span_range_le_three_of_sum {ι : Type*} [Fintype ι] {V : Type*}
    [AddCommGroup V] [Module F V] (f : ι → V) (hι : Fintype.card ι = 4) (γ : ι → F) (hγ : γ ≠ 0)
    (hsum : ∑ i, γ i • f i = 0) : Module.finrank F (Submodule.span F (Set.range f)) ≤ 3 := by
  have hnot : ¬ LinearIndependent F f := by
    intro hli
    obtain ⟨i, hi⟩ : ∃ i, γ i ≠ 0 := by
      by_contra! H
      exact hγ (funext H)
    exact hi (Fintype.linearIndependent_iff.mp hli γ hsum i)
  have h₁ : Module.finrank F (Submodule.span F (Set.range f)) ≤ 4 := by
    have := finrank_range_le_card (R := F) f
    rw [Set.finrank, hι] at this
    exact this
  have h₂ : Module.finrank F (Submodule.span F (Set.range f)) ≠ 4 := by
    intro h4
    apply hnot
    rw [linearIndependent_iff_card_eq_finrank_span, hι, Set.finrank, h4]
  omega

/-- Every tensor of format `4 × 3 × 3` has rank at most seven, over every field. -/
theorem tensorRank_le_seven_of_four_three_three (Y : Tensor 4 3 3 F) : tensorRank Y ≤ 7 := by
  classical
  set Ysl : Fin 4 → Matrix (Fin 3) (Fin 3) F := fun i => Matrix.of fun j o => Y i j o with hYsl
  have hfin : ∀ (h k : Vec 3 F), h ≠ 0 → k ≠ 0 → (∃ s : Finset (Matrix (Fin 3) (Fin 3) F),
      s.card ≤ 3 ∧ (∀ M ∈ s, ∃ u w : Vec 3 F, M = vecMulVec u w) ∧
      ∀ i, Ysl i ∈ Submodule.span F (s : Set (Matrix (Fin 3) (Fin 3) F)) ⊔
        LinearMap.ker (borderMap h k)) → tensorRank Y ≤ 7 := by
    rintro h k hh hk ⟨s, hs3, hs, hY⟩
    have := tensorRank_le_card_add_four Y h k hh hk s hs hY
    omega
  have hψsum : ∀ (h k : Vec 3 F) (γ : Vec 4 F),
      borderMap h k (∑ i, γ i • Ysl i) = ∑ i, γ i • borderMap h k (Ysl i) := by
    intro h k γ
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  set k : Vec 3 F := Pi.single 0 1 with hkdef
  have hk : k ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp [hkdef] at this
  -- a nonzero combination of the slices annihilating `k`
  obtain ⟨β, hβ, hβk⟩ : ∃ β : Vec 4 F, β ≠ 0 ∧ ∑ i, β i • (Ysl i *ᵥ k) = 0 := by
    have hnot : ¬ LinearIndependent F (fun i => Ysl i *ᵥ k) := by
      intro hli
      have := hli.fintype_card_le_finrank
      simp at this
    obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hnot
    exact ⟨g, fun h0 => hi (by rw [h0]; rfl), hg⟩
  set S := ∑ i, β i • Ysl i with hS
  have hSk : S *ᵥ k = 0 := by
    rw [hS, Matrix.sum_mulVec]
    simpa only [Matrix.smul_mulVec] using hβk
  have hdetS : S.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨k, hk, hSk⟩
  obtain ⟨h, hh, hhS⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdetS
  have hψS : ∑ i, β i • borderMap h k (Ysl i) = 0 := by
    rw [← hψsum, ← hS, borderMap_apply, hhS, hSk, Prod.mk_zero_zero]
  by_cases ha : ∃ i, h ⬝ᵥ (Ysl i *ᵥ k) ≠ 0
  · obtain ⟨i, hi⟩ := ha
    exact hfin h k hh hk (exists_clear_of_corner h k Ysl
      (finrank_span_range_le_three_of_sum _ (by simp) β hβ hψS)
      ⟨Ysl i, Submodule.subset_span ⟨i, rfl⟩, hi⟩)
  push Not at ha
  by_cases hb : ∃ γ : Vec 4 F, h ᵥ* (∑ i, γ i • Ysl i) = 0 ∧ (∑ i, γ i • Ysl i) *ᵥ k ≠ 0
  · -- a combination annihilated by `h` but not by `k`
    obtain ⟨γ, hγh, hγk⟩ := hb
    set X := ∑ i, γ i • Ysl i with hX
    have hdetX : X.det = 0 := Matrix.exists_vecMul_eq_zero_iff.mp ⟨h, hh, hγh⟩
    obtain ⟨k', hk', hXk'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetX
    have hγ : γ ≠ 0 := by
      rintro rfl
      apply hγk
      simp [hX]
    have hψX : ∑ i, γ i • borderMap h k' (Ysl i) = 0 := by
      rw [← hψsum, ← hX, borderMap_apply, hγh, hXk', Prod.mk_zero_zero]
    by_cases hα : ∃ i, h ⬝ᵥ (Ysl i *ᵥ k') ≠ 0
    · obtain ⟨i, hi⟩ := hα
      exact hfin h k' hh hk' (exists_clear_of_corner h k' Ysl
        (finrank_span_range_le_three_of_sum _ (by simp) γ hγ hψX)
        ⟨Ysl i, Submodule.subset_span ⟨i, rfl⟩, hi⟩)
    push Not at hα
    have hli : LinearIndependent F ![k, k'] := by
      rw [LinearIndependent.pair_iff]
      intro a b hab
      have e := congrArg (fun v => X *ᵥ v) hab
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hXk', smul_zero, add_zero,
        Matrix.mulVec_zero] at e
      have ha0 : a = 0 := by
        by_contra ha0
        exact hγk ((smul_eq_zero.mp e).resolve_left ha0)
      subst ha0
      rw [zero_smul, zero_add] at hab
      exact ⟨rfl, (smul_eq_zero.mp hab).resolve_right hk'⟩
    exact tensorRank_le_seven_of_vecMul_two Y h k k' hh hli ha hα
  -- every combination annihilated by `h` is annihilated by `k`
  push Not at hb
  obtain ⟨κ, hκ⟩ := exists_dotProduct_eq_one₈ hh
  obtain ⟨η, hη⟩ : ∃ η : Vec 3 F, η ⬝ᵥ k = 1 := by
    obtain ⟨η, hη⟩ := exists_dotProduct_eq_one₈ hk
    exact ⟨η, by rw [dotProduct_comm]; exact hη⟩
  let Γ : Option (Fin 4) → Matrix (Fin 3) (Fin 3) F := fun o => o.elim (vecMulVec κ η) Ysl
  have hdim2 : Module.finrank F (Submodule.span F (Set.range (borderMap h k ∘ Ysl))) ≤ 2 := by
    let L := (borderMap h k).comp (Fintype.linearCombination F Ysl)
    let Lh := (LinearMap.fst F (Vec 3 F) (Vec 3 F)).comp L
    have hL : ∀ γ, L γ = (h ᵥ* ∑ i, γ i • Ysl i, (∑ i, γ i • Ysl i) *ᵥ k) := fun γ => by
      simp only [L, LinearMap.comp_apply, Fintype.linearCombination_apply, borderMap_apply]
    have hLh : ∀ γ, Lh γ = h ᵥ* ∑ i, γ i • Ysl i := fun γ => by
      simp only [Lh, LinearMap.comp_apply, LinearMap.fst_apply, hL]
    have hker : LinearMap.ker L = LinearMap.ker Lh := by
      ext γ
      simp only [LinearMap.mem_ker, hL, hLh, Prod.mk_eq_zero]
      exact ⟨fun h' => h'.1, fun h' => ⟨h', hb γ h'⟩⟩
    have hrange : LinearMap.range L = Submodule.span F (Set.range (borderMap h k ∘ Ysl)) := by
      rw [LinearMap.range_comp, Fintype.range_linearCombination, Submodule.map_span,
        ← Set.range_comp]
    have hLh2 : Module.finrank F (LinearMap.range Lh) ≤ 2 := by
      have hne : LinearMap.range Lh ≠ ⊤ := by
        intro htop
        obtain ⟨γ, hγ⟩ : η ∈ LinearMap.range Lh := htop ▸ Submodule.mem_top
        rw [hLh] at hγ
        have e : (h ᵥ* ∑ i, γ i • Ysl i) ⬝ᵥ k = 0 := by
          rw [← Matrix.dotProduct_mulVec, Matrix.sum_mulVec, dotProduct_sum]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [Matrix.smul_mulVec, dotProduct_smul, ha i, smul_zero]
        rw [hγ, hη] at e
        exact one_ne_zero e
      have := Submodule.finrank_lt hne
      rw [Module.finrank_fin_fun] at this
      omega
    have h1 := LinearMap.finrank_range_add_finrank_ker L
    have h2 := LinearMap.finrank_range_add_finrank_ker Lh
    rw [hker] at h1
    rw [← hrange]
    omega
  have hdim3 : Module.finrank F (Submodule.span F (Set.range (borderMap h k ∘ Γ))) ≤ 3 := by
    have hsub : Submodule.span F (Set.range (borderMap h k ∘ Γ)) ≤
        Submodule.span F (Set.range (borderMap h k ∘ Ysl)) ⊔
          Submodule.span F {borderMap h k (vecMulVec κ η)} := by
      rw [Submodule.span_le]
      rintro _ ⟨o, rfl⟩
      cases o with
      | none => exact Submodule.mem_sup_right (Submodule.subset_span rfl)
      | some i => exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩)
    have h1 := Submodule.finrank_mono hsub
    have h2 := Submodule.finrank_add_le_finrank_add_finrank
      (Submodule.span F (Set.range (borderMap h k ∘ Ysl)))
      (Submodule.span F {borderMap h k (vecMulVec κ η)})
    have h3 : Module.finrank F (Submodule.span F {borderMap h k (vecMulVec κ η)}) ≤ 1 := by
      simpa using finrank_span_le_card (R := F) ({borderMap h k (vecMulVec κ η)} : Set _)
    omega
  have hcorner : ∃ X ∈ Submodule.span F (Set.range Γ), h ⬝ᵥ (X *ᵥ k) ≠ 0 := by
    refine ⟨vecMulVec κ η, Submodule.subset_span ⟨none, rfl⟩, ?_⟩
    rw [vecMulVec_mulVec₈, hη, one_smul, hκ]
    exact one_ne_zero
  obtain ⟨s, hs3, hs, hΓ⟩ := exists_clear_of_corner h k Γ hdim3 hcorner
  exact hfin h k hh hk ⟨s, hs3, hs, fun i => hΓ (some i)⟩

/-- Let `Y` be a tensor of format `a × 3 × 3` and `M` a `3 × 3` matrix with `M 0 0 = 1` such that
`∑ j o, M j o * Y i j o = 0` for every first-mode index `i`. Then the rank of `Y` is at most
eight. -/
private theorem tensorRank_le_eight_of_orth_aux {a : ℕ} (Y : Tensor a 3 3 F)
    (M : Matrix (Fin 3) (Fin 3) F) (hM : M 0 0 = 1) (hY : ∀ i, ∑ j, ∑ o, M j o * Y i j o = 0) :
    tensorRank Y ≤ 8 := by
  refine tensorRank_le (r := 8)
    ⟨![fun i => Y i 0 1 - (Y i 1 1 * (1 - M 1 0) + Y i 2 1 * (1 - M 2 0)),
       fun i => Y i 0 2 - (Y i 1 2 * (1 - M 1 0) + Y i 2 2 * (1 - M 2 0)),
       fun i => Y i 1 0 - (Y i 1 1 * ((M 1 0 * M 0 1 - M 1 1) - M 0 1) +
         Y i 1 2 * ((M 1 0 * M 0 2 - M 1 2) - M 0 2)),
       fun i => Y i 2 0 - (Y i 2 1 * ((M 2 0 * M 0 1 - M 2 1) - M 0 1) +
         Y i 2 2 * ((M 2 0 * M 0 2 - M 2 2) - M 0 2)),
       fun i => Y i 1 1, fun i => Y i 1 2, fun i => Y i 2 1, fun i => Y i 2 2],
     ![![1, 0, 0], ![1, 0, 0], ![-M 1 0, 1, 0], ![-M 2 0, 0, 1],
       ![1 - M 1 0, 1, 0], ![1 - M 1 0, 1, 0], ![1 - M 2 0, 0, 1], ![1 - M 2 0, 0, 1]],
     ![![-M 0 1, 1, 0], ![-M 0 2, 0, 1], ![1, 0, 0], ![1, 0, 0],
       ![(M 1 0 * M 0 1 - M 1 1) - M 0 1, 1, 0], ![(M 1 0 * M 0 2 - M 1 2) - M 0 2, 0, 1],
       ![(M 2 0 * M 0 1 - M 2 1) - M 0 1, 1, 0], ![(M 2 0 * M 0 2 - M 2 2) - M 0 2, 0, 1]], ?_⟩
  intro i j o
  have h := hY i
  simp only [Fin.sum_univ_three] at h
  fin_cases j <;> fin_cases o <;> simp [Fin.sum_univ_succ]
  linear_combination h - Y i 0 0 * hM

/-! Hyperplanes of `3 × 3` matrices. -/

/-- Let `Y` be a tensor of format `a × 3 × 3`, and let `M` be a nonzero `3 × 3` matrix with
`∑ j o, M j o * Y i j o = 0` for every first-mode index `i`, so that every first-mode slice of `Y`
lies in the hyperplane orthogonal to `M`. Then the rank of `Y` is at most eight, over every field.
Equivalently, every hyperplane of the `3 × 3` matrices is spanned by eight matrices of rank one. -/
theorem tensorRank_le_eight_of_sum_mul_eq_zero {a : ℕ} (Y : Tensor a 3 3 F)
    (M : Matrix (Fin 3) (Fin 3) F) (hM : M ≠ 0) (hY : ∀ i, ∑ j, ∑ o, M j o * Y i j o = 0) :
    tensorRank Y ≤ 8 := by
  classical
  obtain ⟨p, q, hpq⟩ : ∃ p q, M p q ≠ 0 := by
    by_contra! H
    exact hM (Matrix.ext H)
  set σ := Equiv.swap (0 : Fin 3) p with hσ
  set τ := Equiv.swap (0 : Fin 3) q with hτ
  have h := tensorRank_le_eight_of_orth_aux (Y.reindex (Equiv.refl (Fin a)) σ τ)
    (fun j o => (M p q)⁻¹ * M (σ j) (τ o)) (by simp [hσ, hτ, inv_mul_cancel₀ hpq]) fun i => by
      have e : ∑ j, ∑ o, (M p q)⁻¹ * M (σ j) (τ o) * Y i (σ j) (τ o) =
          (M p q)⁻¹ * ∑ j, ∑ o, M j o * Y i j o := by
        rw [Finset.mul_sum, ← Equiv.sum_comp σ (fun j => (M p q)⁻¹ * ∑ o, M j o * Y i j o)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, ← Equiv.sum_comp τ (fun o => (M p q)⁻¹ * (M (σ j) o * Y i (σ j) o))]
        exact Finset.sum_congr rfl fun o _ => by ring
      exact e.trans (by rw [hY i, mul_zero])
  rwa [tensorRank_reindex_eq] at h

/-- Every tensor of format `5 × 3 × 3` has rank at most eight, over every field. The five slices
lie in a hyperplane of the `3 × 3` matrices. -/
theorem tensorRank_le_eight_of_five_three_three (Y : Tensor 5 3 3 F) : tensorRank Y ≤ 8 := by
  classical
  have hker : 0 < Module.finrank F (LinearMap.ker Y.flatFirst.mulVecLin) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Y.flatFirst.mulVecLin
    have h2 : Y.flatFirst.rank ≤ 5 := (Matrix.rank_le_card_height _).trans (Fintype.card_fin 5).le
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin] at h1
    unfold Matrix.rank at h2
    omega
  obtain ⟨⟨v, hv⟩, hv0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker
  refine tensorRank_le_eight_of_sum_mul_eq_zero Y (Matrix.of fun j o => v (j, o)) ?_ fun i => ?_
  · intro h0
    apply hv0
    ext x
    exact congrFun (congrFun h0 x.1) x.2
  · have e := congrFun (LinearMap.mem_ker.mp hv) i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Tensor.flatFirst,
      Pi.zero_apply] at e
    rw [← e, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun o _ => mul_comm _ _

/-! Tensors with small second and third flattenings. -/

/-- Let `T'` be a tensor whose first flattening has rank at most four and whose second and third
flattenings have rank at most three. Then the rank of `T'` is at most seven, over every field. -/
theorem tensorRank_le_seven_of_rank_flat_le_four_three_three {T' : Tensor m' n' k' F}
    (h₁ : T'.flatFirst.rank ≤ 4) (h₂ : T'.flatSecond.rank ≤ 3) (h₃ : T'.flatThird.rank ≤ 3) :
    tensorRank T' ≤ 7 := by
  by_cases s₁ : T'.flatFirst.rank ≤ 3
  · exact (tensorRank_le_six_of_rank_flat_le_three s₁ h₂ h₃).trans (by norm_num)
  obtain ⟨-, b₂, -⟩ := tensorRank_le_mul_rank_flat T'
  by_cases s : T'.flatSecond.rank ≤ 2 ∨ T'.flatThird.rank ≤ 2
  · rcases s with s | s
    · exact b₂.trans ((Nat.mul_le_mul s h₃).trans (by norm_num))
    · exact b₂.trans ((Nat.mul_le_mul h₂ s).trans (by norm_num))
  push Not at s
  obtain ⟨Y, hY⟩ := exists_equivalent_of_rank_flat T' (a := 4) (b := 3) (c := 3) (by omega)
    (by omega) (by omega)
  exact hY.tensorRank_eq.le.trans (tensorRank_le_seven_of_four_three_three Y)

/-- Let `T'` be a tensor whose first flattening has rank at most five and whose second and third
flattenings have rank at most three. Then the rank of `T'` is at most eight, over every field. -/
theorem tensorRank_le_eight_of_rank_flat_le_five_three_three {T' : Tensor m' n' k' F}
    (h₁ : T'.flatFirst.rank ≤ 5) (h₂ : T'.flatSecond.rank ≤ 3) (h₃ : T'.flatThird.rank ≤ 3) :
    tensorRank T' ≤ 8 := by
  by_cases s₁ : T'.flatFirst.rank ≤ 4
  · exact (tensorRank_le_seven_of_rank_flat_le_four_three_three s₁ h₂ h₃).trans (by norm_num)
  obtain ⟨-, b₂, -⟩ := tensorRank_le_mul_rank_flat T'
  by_cases s : T'.flatSecond.rank ≤ 2 ∨ T'.flatThird.rank ≤ 2
  · rcases s with s | s
    · exact b₂.trans ((Nat.mul_le_mul s h₃).trans (by norm_num))
    · exact b₂.trans ((Nat.mul_le_mul h₂ s).trans (by norm_num))
  push Not at s
  obtain ⟨Y, hY⟩ := exists_equivalent_of_rank_flat T' (a := 5) (b := 3) (c := 3) (by omega)
    (by omega) (by omega)
  exact hY.tensorRank_eq.le.trans (tensorRank_le_eight_of_five_three_three Y)

/-- A tensor whose second and third flattenings have rank at most three has rank at most the rank of
its first flattening plus three, over every field. In terms of matrix spaces, every space `U` of
`3 × 3` matrices lies in a space of dimension at most `dim U + 3` spanned by matrices of rank
one. -/
theorem tensorRank_le_rank_flatFirst_add_three {T' : Tensor m' n' k' F}
    (h₂ : T'.flatSecond.rank ≤ 3) (h₃ : T'.flatThird.rank ≤ 3) :
    tensorRank T' ≤ T'.flatFirst.rank + 3 := by
  obtain ⟨b₁, b₂, -⟩ := tensorRank_le_mul_rank_flat T'
  rcases Nat.lt_or_ge T'.flatFirst.rank 2 with s | s
  · have := Nat.mul_le_mul_left T'.flatFirst.rank h₂
    have : T'.flatFirst.rank * 3 ≤ T'.flatFirst.rank + 3 := by
      interval_cases T'.flatFirst.rank <;> norm_num
    omega
  rcases Nat.lt_or_ge T'.flatFirst.rank 3 with s' | s'
  · have := tensorRank_le_five_of_rank_flat_le (T' := T'.cycle) h₂ h₃
      (by show T'.flatFirst.rank ≤ 2; omega)
    rw [tensorRank_cycle] at this
    omega
  rcases Nat.lt_or_ge T'.flatFirst.rank 4 with s'' | s''
  · have := tensorRank_le_six_of_rank_flat_le_three (T' := T') (by omega) h₂ h₃
    omega
  rcases Nat.lt_or_ge T'.flatFirst.rank 5 with s₄ | s₄
  · have := tensorRank_le_seven_of_rank_flat_le_four_three_three (T' := T') (by omega) h₂ h₃
    omega
  rcases Nat.lt_or_ge T'.flatFirst.rank 6 with s₅ | s₅
  · have := tensorRank_le_eight_of_rank_flat_le_five_three_three (T' := T') (by omega) h₂ h₃
    omega
  have := Nat.mul_le_mul h₂ h₃
  omega

/-- A tensor whose second and third flattenings have rank at most two has rank at most the rank of
its first flattening plus one, over every field. -/
theorem tensorRank_le_rank_flatFirst_add_one {T' : Tensor m' n' k' F}
    (h₂ : T'.flatSecond.rank ≤ 2) (h₃ : T'.flatThird.rank ≤ 2) :
    tensorRank T' ≤ T'.flatFirst.rank + 1 := by
  obtain ⟨b₁, b₂, -⟩ := tensorRank_le_mul_rank_flat T'
  rcases Nat.lt_or_ge T'.flatFirst.rank 2 with s | s
  · have := Nat.mul_le_mul_left T'.flatFirst.rank h₂
    have : T'.flatFirst.rank * 2 ≤ T'.flatFirst.rank + 1 := by
      interval_cases T'.flatFirst.rank <;> norm_num
    omega
  rcases Nat.lt_or_ge T'.flatFirst.rank 3 with s' | s'
  · have := tensorRank_le_three_of_rank_flat_le_two (T' := T') (by omega) h₂ h₃
    omega
  have := Nat.mul_le_mul h₂ h₃
  omega

/-- A tensor whose second and third flattenings have rank at most three, one of them at most two,
has rank at most the rank of its first flattening plus two, over every field. -/
theorem tensorRank_le_rank_flatFirst_add_two {T' : Tensor m' n' k' F}
    (h₂ : T'.flatSecond.rank ≤ 3) (h₃ : T'.flatThird.rank ≤ 3)
    (h : T'.flatSecond.rank ≤ 2 ∨ T'.flatThird.rank ≤ 2) :
    tensorRank T' ≤ T'.flatFirst.rank + 2 := by
  obtain ⟨b₁, b₂, b₃⟩ := tensorRank_le_mul_rank_flat T'
  rcases Nat.lt_or_ge T'.flatFirst.rank 2 with s | s
  · have := Nat.mul_le_mul_left T'.flatFirst.rank h₂
    have : T'.flatFirst.rank * 3 ≤ T'.flatFirst.rank + 2 + T'.flatFirst.rank := by
      interval_cases T'.flatFirst.rank <;> norm_num
    omega
  rcases Nat.lt_or_ge T'.flatFirst.rank 3 with s' | s'
  · rcases h with h | h
    · have := Nat.mul_le_mul (show T'.flatFirst.rank ≤ 2 by omega) h
      omega
    · have := Nat.mul_le_mul h (show T'.flatFirst.rank ≤ 2 by omega)
      omega
  rcases Nat.lt_or_ge T'.flatFirst.rank 4 with s'' | s''
  · rcases h with h | h
    · have := tensorRank_le_five_of_rank_flat_le (T' := T'.cycle.cycle) h₃
        (by show T'.flatFirst.rank ≤ 3; omega) h
      rw [tensorRank_cycle, tensorRank_cycle] at this
      omega
    · have := tensorRank_le_five_of_rank_flat_le (T' := T') (by omega) h₂ h
      omega
  rcases h with h | h
  · have := Nat.mul_le_mul h h₃
    omega
  · have := Nat.mul_le_mul h₂ h
    omega

/-! The projection inequalities in the corner of the second blocks. -/

/-- The projection inequality of Buczyński, Postinghel and Rupniewski, restricted to the corner of
the second blocks. Let `D` be a decomposition of length `r` of `T ⊕ T'` with terms
`a t ⊗ b t ⊗ c t`. Let `E` be the span of the second-block parts of the vectors `a t` over the terms
whose vector `b t` has a nonzero first-block part. Let `Z` be the span of the third-mode slices of
`T'` together with the matrices formed by the second-block parts of `a t` and `b t` over the terms
whose vector `b t` vanishes on the first block. Then `R(T) + dim E + dim Z ≤ r`. -/
theorem tensorRank_add_finrank_add_finrank_corner_le (T : Tensor m n k F) (T' : Tensor m' n' k' F)
    {r : ℕ} (D : Decomposition (T.directSum T') r) :
    tensorRank T + Module.finrank F (Submodule.span F ((fun t i => D.a t (Fin.natAdd m i)) ''
        {t | (fun j => D.b t (Fin.castAdd n' j)) ≠ 0})) +
      Module.finrank F ↥(Submodule.span F (Set.range fun o (p : Fin m' × Fin n') => T' p.1 p.2 o) ⊔
        Submodule.span F ((fun t (p : Fin m' × Fin n') =>
          D.a t (Fin.natAdd m p.1) * D.b t (Fin.natAdd n p.2)) ''
          {t | (fun j => D.b t (Fin.castAdd n' j)) = 0})) ≤ r := by
  have key := tensorRank_add_finrank_add_finrank_slices_le T T' D
  set W := Submodule.span F (Set.range fun o (p : Fin (m + m') × Fin (n + n')) =>
      T.directSum T' p.1 p.2 (Fin.natAdd k o)) ⊔
    Submodule.span F ((fun t (p : Fin (m + m') × Fin (n + n')) => D.a t p.1 * D.b t p.2) ''
      {t | (fun j => D.b t (Fin.castAdd n' j)) = 0}) with hW
  let ρ : (Fin (m + m') × Fin (n + n') → F) →ₗ[F] (Fin m' × Fin n' → F) :=
    LinearMap.funLeft F F (fun q : Fin m' × Fin n' => (Fin.natAdd m q.1, Fin.natAdd n q.2))
  have hle : Submodule.span F (Set.range fun o (p : Fin m' × Fin n') => T' p.1 p.2 o) ⊔
      Submodule.span F ((fun t (p : Fin m' × Fin n') =>
        D.a t (Fin.natAdd m p.1) * D.b t (Fin.natAdd n p.2)) ''
        {t | (fun j => D.b t (Fin.castAdd n' j)) = 0}) ≤ W.map ρ := by
    apply sup_le
    · rw [Submodule.span_le]
      rintro _ ⟨o, rfl⟩
      refine ⟨_, Submodule.mem_sup_left (Submodule.subset_span ⟨o, rfl⟩), ?_⟩
      funext p
      simp [ρ, LinearMap.funLeft_apply]
    · rw [Submodule.span_le]
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨_, Submodule.mem_sup_right (Submodule.subset_span ⟨t, ht, rfl⟩), rfl⟩
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_map_le ρ W
  omega

/-- A decomposition of `T ⊕ T'` gives a decomposition of `T.swap ⊕ T'.swap` with the first two
factors of every term exchanged. -/
private def swapDecomposition {T : Tensor m n k F} {T' : Tensor m' n' k' F} {r : ℕ}
    (D : Decomposition (T.directSum T') r) : Decomposition (T.swap.directSum T'.swap) r where
  a := D.b
  b := D.a
  c := D.c
  coefficients j i o := by
    rw [← Tensor.directSum_swap]
    simp only [Tensor.swap, D.coefficients]
    exact Finset.sum_congr rfl fun t _ => by ring

/-- The projection inequality of `tensorRank_add_finrank_add_finrank_corner_le` with the first two
modes exchanged. Let `D` be a decomposition of length `r` of `T ⊕ T'` with terms `a t ⊗ b t ⊗ c t`.
Let `G` be the span of the second-block parts of the vectors `b t` over the terms whose vector `a t`
has a nonzero first-block part. Let `Z` be the span of the third-mode slices of `T'` together with
the matrices formed by the second-block parts of `a t` and `b t` over the terms whose vector `a t`
vanishes on the first block. Then `R(T) + dim G + dim Z ≤ r`. -/
theorem tensorRank_add_finrank_add_finrank_corner_le' (T : Tensor m n k F) (T' : Tensor m' n' k' F)
    {r : ℕ} (D : Decomposition (T.directSum T') r) :
    tensorRank T + Module.finrank F (Submodule.span F ((fun t j => D.b t (Fin.natAdd n j)) ''
        {t | (fun i => D.a t (Fin.castAdd m' i)) ≠ 0})) +
      Module.finrank F ↥(Submodule.span F (Set.range fun o (p : Fin m' × Fin n') => T' p.1 p.2 o) ⊔
        Submodule.span F ((fun t (p : Fin m' × Fin n') =>
          D.a t (Fin.natAdd m p.1) * D.b t (Fin.natAdd n p.2)) ''
          {t | (fun i => D.a t (Fin.castAdd m' i)) = 0})) ≤ r := by
  have key := tensorRank_add_finrank_add_finrank_corner_le T.swap T'.swap (swapDecomposition D)
  rw [tensorRank_swap] at key
  let τ : (Fin m' × Fin n' → F) ≃ₗ[F] (Fin n' × Fin m' → F) :=
    LinearEquiv.funCongrLeft F F (Equiv.prodComm (Fin n') (Fin m'))
  set Z := Submodule.span F (Set.range fun o (p : Fin m' × Fin n') => T' p.1 p.2 o) ⊔
    Submodule.span F ((fun t (p : Fin m' × Fin n') =>
      D.a t (Fin.natAdd m p.1) * D.b t (Fin.natAdd n p.2)) ''
      {t | (fun i => D.a t (Fin.castAdd m' i)) = 0}) with hZ
  have hle : Z.map (τ : (Fin m' × Fin n' → F) →ₗ[F] (Fin n' × Fin m' → F)) ≤
      Submodule.span F (Set.range fun o (p : Fin n' × Fin m') => T'.swap p.1 p.2 o) ⊔
        Submodule.span F ((fun t (p : Fin n' × Fin m') =>
          D.b t (Fin.natAdd n p.1) * D.a t (Fin.natAdd m p.2)) ''
          {t | (fun i => D.a t (Fin.castAdd m' i)) = 0}) := by
    rw [hZ, Submodule.map_sup, Submodule.map_span, Submodule.map_span]
    apply sup_le_sup
    · apply Submodule.span_mono
      rintro _ ⟨_, ⟨o, rfl⟩, rfl⟩
      exact ⟨o, by funext p; rfl⟩
    · apply Submodule.span_mono
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨t, ht, ?_⟩
      funext p
      simp only [τ, LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
        Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
      ring
  refine le_trans (Nat.add_le_add (Nat.add_le_add le_rfl le_rfl) ?_) key
  rw [← LinearEquiv.finrank_map_eq τ Z]
  exact Submodule.finrank_mono hle

/-! The residual bound. -/

/-- Let `T'` and `Y` be tensors whose third-mode slices are matrices of the same format, and let `Γ`
be a set of matrices of rank at most one. If every third-mode slice of `T'` lies in the span of `Γ`
and of the third-mode slices of `Y`, then `R(T') ≤ dim span Γ + R(Y)`. -/
theorem tensorRank_le_finrank_add_tensorRank_of_flatThird_mem {T' : Tensor m' n' k' F} {d : ℕ}
    (Y : Tensor m' n' d F) (Γ : Set (Fin m' × Fin n' → F))
    (hΓ : ∀ y ∈ Γ, ∃ (u : Vec m' F) (w : Vec n' F), ∀ i j, y (i, j) = u i * w j)
    (hrow : ∀ o, (fun p : Fin m' × Fin n' => T' p.1 p.2 o) ∈
      Submodule.span F Γ ⊔
        Submodule.span F (Set.range fun o (p : Fin m' × Fin n') => Y p.1 p.2 o)) :
    tensorRank T' ≤ Module.finrank F (Submodule.span F Γ) + tensorRank Y := by
  classical
  obtain ⟨DY⟩ := hasDecomposition_tensorRank Y
  set s := tensorRank Y
  let ab : Fin s → (Fin m' × Fin n' → F) := fun t p => DY.a t p.1 * DY.b t p.2
  have hY : Submodule.span F (Set.range fun o (p : Fin m' × Fin n') => Y p.1 p.2 o) ≤
      Submodule.span F (Set.range ab) := by
    rw [Submodule.span_le]
    rintro _ ⟨o, rfl⟩
    show (fun p : Fin m' × Fin n' => Y p.1 p.2 o) ∈ _
    have e : (fun p : Fin m' × Fin n' => Y p.1 p.2 o) = ∑ t, DY.c t o • ab t := by
      funext p
      simp only [DY.coefficients, ab, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [e]
    exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  have hcover : ∀ y ∈ Γ ∪ Set.range ab,
      ∃ (u : Vec m' F) (w : Vec n' F), ∀ i j, y (i, j) = u i * w j := by
    rintro y (hy | ⟨t, rfl⟩)
    · exact hΓ y hy
    · exact ⟨DY.a t, DY.b t, fun i j => rfl⟩
  have hR := tensorRank_le_finrank_span_of_flatThird_mem (T' := T') (Γ ∪ Set.range ab) hcover
    fun o => by
      rw [Submodule.span_union]
      exact sup_le_sup_left hY _ (hrow o)
  have h1 : Module.finrank F (Submodule.span F (Γ ∪ Set.range ab)) ≤
      Module.finrank F (Submodule.span F Γ) +
        Module.finrank F (Submodule.span F (Set.range ab)) := by
    rw [Submodule.span_union]
    exact Submodule.finrank_add_le_finrank_add_finrank _ _
  have h2 : Module.finrank F (Submodule.span F (Set.range ab)) ≤ s := by
    simpa [Set.finrank] using finrank_range_le_card (R := F) ab
  omega

/-- Let `l` and `u` be two or three, and let `Y` be a tensor whose first and second flattenings
have rank at most `l` and `u`. Write `ρ₃` for the rank of its third flattening. Then
`R(Y) + 3 ≤ ρ₃ + l + u`, over every field. -/
theorem tensorRank_add_three_le_rank_flatThird_add {d : ℕ} {Y : Tensor m' n' d F} {l u : ℕ}
    (hl₂ : 2 ≤ l) (hl₃ : l ≤ 3) (hu₂ : 2 ≤ u) (hu₃ : u ≤ 3) (h₁ : Y.flatFirst.rank ≤ l)
    (h₂ : Y.flatSecond.rank ≤ u) : tensorRank Y + 3 ≤ Y.flatThird.rank + l + u := by
  have e : tensorRank Y.cycle.cycle = tensorRank Y := by rw [tensorRank_cycle, tensorRank_cycle]
  have e₁ : Y.cycle.cycle.flatFirst.rank = Y.flatThird.rank := rfl
  have e₂ : Y.cycle.cycle.flatSecond.rank = Y.flatFirst.rank := rfl
  have e₃ : Y.cycle.cycle.flatThird.rank = Y.flatSecond.rank := rfl
  rcases Nat.lt_or_ge l 3 with hl | hl
  · rcases Nat.lt_or_ge u 3 with hu | hu
    · have := tensorRank_le_rank_flatFirst_add_one (T' := Y.cycle.cycle) (by omega) (by omega)
      omega
    · have := tensorRank_le_rank_flatFirst_add_two (T' := Y.cycle.cycle) (by omega) (by omega)
        (Or.inl (by omega))
      omega
  · rcases Nat.lt_or_ge u 3 with hu | hu
    · have := tensorRank_le_rank_flatFirst_add_two (T' := Y.cycle.cycle) (by omega) (by omega)
        (Or.inr (by omega))
      omega
    · have := tensorRank_le_rank_flatFirst_add_three (T' := Y.cycle.cycle) (by omega) (by omega)
      omega

/-- The residual bound, the form used here of inequality (12) of Pullagurla's preprint (Zenodo
10.5281/zenodo.25571820). Let `D` be a decomposition of length `r` of `T ⊕ T'` with terms
`a t ⊗ b t ⊗ c t`. Let `E` be the span of the second-block parts of the vectors `a t` over the terms
whose vector `b t` has a nonzero first-block part, let `G` be the span of the second-block parts of
the vectors `b t` over the terms whose vector `a t` has a nonzero first-block part, and suppose that
`E` and `G` have dimension two or three. Let `S` be the span of the third-mode slices of `T'`, and
let `P` be the span of the matrices formed by the second-block parts of `a t` and `b t` over the
terms whose vector `a t` or `b t` vanishes on the first block. Then
`R(T') + 3 ≤ dim (S + P) + dim E + dim G`. -/
theorem tensorRank_add_three_le_finrank_sup_corner (T : Tensor m n k F) (T' : Tensor m' n' k' F)
    {r : ℕ} (D : Decomposition (T.directSum T') r)
    (hE₂ : 2 ≤ Module.finrank F (Submodule.span F ((fun t i => D.a t (Fin.natAdd m i)) ''
        {t | (fun j => D.b t (Fin.castAdd n' j)) ≠ 0})))
    (hE₃ : Module.finrank F (Submodule.span F ((fun t i => D.a t (Fin.natAdd m i)) ''
        {t | (fun j => D.b t (Fin.castAdd n' j)) ≠ 0})) ≤ 3)
    (hG₂ : 2 ≤ Module.finrank F (Submodule.span F ((fun t j => D.b t (Fin.natAdd n j)) ''
        {t | (fun i => D.a t (Fin.castAdd m' i)) ≠ 0})))
    (hG₃ : Module.finrank F (Submodule.span F ((fun t j => D.b t (Fin.natAdd n j)) ''
        {t | (fun i => D.a t (Fin.castAdd m' i)) ≠ 0})) ≤ 3) :
    tensorRank T' + 3 ≤
      Module.finrank F ↥(Submodule.span F (Set.range fun o (p : Fin m' × Fin n') => T' p.1 p.2 o) ⊔
        Submodule.span F ((fun t (p : Fin m' × Fin n') =>
          D.a t (Fin.natAdd m p.1) * D.b t (Fin.natAdd n p.2)) ''
          {t | (fun i => D.a t (Fin.castAdd m' i)) = 0 ∨
            (fun j => D.b t (Fin.castAdd n' j)) = 0})) +
      Module.finrank F (Submodule.span F ((fun t i => D.a t (Fin.natAdd m i)) ''
        {t | (fun j => D.b t (Fin.castAdd n' j)) ≠ 0})) +
      Module.finrank F (Submodule.span F ((fun t j => D.b t (Fin.natAdd n j)) ''
        {t | (fun i => D.a t (Fin.castAdd m' i)) ≠ 0})) := by
  classical
  set E := Submodule.span F ((fun t i => D.a t (Fin.natAdd m i)) ''
    {t | (fun j => D.b t (Fin.castAdd n' j)) ≠ 0}) with hEdef
  set G := Submodule.span F ((fun t j => D.b t (Fin.natAdd n j)) ''
    {t | (fun i => D.a t (Fin.castAdd m' i)) ≠ 0}) with hGdef
  set q : Fin r → (Fin m' × Fin n' → F) :=
    fun t p => D.a t (Fin.natAdd m p.1) * D.b t (Fin.natAdd n p.2) with hqdef
  set J : Set (Fin r) := {t | (fun i => D.a t (Fin.castAdd m' i)) = 0 ∨
    (fun j => D.b t (Fin.castAdd n' j)) = 0} with hJ
  set P := Submodule.span F (q '' J) with hP
  set S := Submodule.span F (Set.range fun o (p : Fin m' × Fin n') => T' p.1 p.2 o) with hS
  -- the matrices whose columns lie in `E` and whose rows lie in `G`
  let EG : Submodule F (Fin m' × Fin n' → F) :=
    (⨅ j : Fin n', E.comap (LinearMap.funLeft F F (fun i : Fin m' => (i, j)))) ⊓
      ⨅ i : Fin m', G.comap (LinearMap.funLeft F F (fun j : Fin n' => (i, j)))
  have hmemEG : ∀ y, y ∈ EG ↔ (∀ j, (fun i => y (i, j)) ∈ E) ∧ ∀ i, (fun j => y (i, j)) ∈ G := by
    intro y
    simp only [EG, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap]
    rfl
  have hqEG : ∀ t ∉ J, q t ∈ EG := by
    intro t ht
    simp only [hJ, Set.mem_ofPred_eq, not_or] at ht
    have haE : (fun i => D.a t (Fin.natAdd m i)) ∈ E := Submodule.subset_span ⟨t, ht.2, rfl⟩
    have hbG : (fun j => D.b t (Fin.natAdd n j)) ∈ G := Submodule.subset_span ⟨t, ht.1, rfl⟩
    rw [hmemEG]
    refine ⟨fun j => ?_, fun i => ?_⟩
    · have e : (fun i => q t (i, j)) =
          D.b t (Fin.natAdd n j) • (fun i => D.a t (Fin.natAdd m i)) := by
        funext i
        simp only [hqdef, Pi.smul_apply, smul_eq_mul]
        ring
      rw [e]
      exact E.smul_mem _ haE
    · have e : (fun j => q t (i, j)) =
          D.a t (Fin.natAdd m i) • (fun j => D.b t (Fin.natAdd n j)) := by
        funext j
        simp only [hqdef, Pi.smul_apply, smul_eq_mul]
      rw [e]
      exact G.smul_mem _ hbG
  -- each slice of `T'` splits along the terms
  have hslice : ∀ o, (fun p : Fin m' × Fin n' => T' p.1 p.2 o) =
      ∑ t, D.c t (Fin.natAdd k o) • q t := by
    intro o
    funext p
    have := D.coefficients (Fin.natAdd m p.1) (Fin.natAdd n p.2) (Fin.natAdd k o)
    rw [Tensor.directSum_right] at this
    simp only [this, hqdef, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun t _ => by ring
  let pp : Fin k' → (Fin m' × Fin n' → F) :=
    fun o => ∑ t ∈ univ.filter (· ∈ J), D.c t (Fin.natAdd k o) • q t
  let uu : Fin k' → (Fin m' × Fin n' → F) :=
    fun o => ∑ t ∈ univ.filter (· ∉ J), D.c t (Fin.natAdd k o) • q t
  have hsplit : ∀ o, (fun p : Fin m' × Fin n' => T' p.1 p.2 o) = pp o + uu o := by
    intro o
    rw [hslice o]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hppP : ∀ o, pp o ∈ P := fun o => Submodule.sum_mem _ fun t ht =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, (Finset.mem_filter.mp ht).2, rfl⟩)
  have huuEG : ∀ o, uu o ∈ EG := fun o => Submodule.sum_mem _ fun t ht =>
    Submodule.smul_mem _ _ (hqEG t (Finset.mem_filter.mp ht).2)
  -- a complement of `P ⊓ EG` inside `EG`
  obtain ⟨C, hdisj, hsup⟩ :=
    IsModularLattice.exists_disjoint_and_sup_eq (inf_le_right : P ⊓ EG ≤ EG)
  have hCEG : C ≤ EG := le_sup_right.trans hsup.le
  have hdec : ∀ o, ∃ y ∈ P ⊓ EG, ∃ z ∈ C, y + z = uu o := fun o =>
    Submodule.mem_sup.mp (by rw [hsup]; exact huuEG o)
  choose y hy z hz hyz using hdec
  let Y : Tensor m' n' k' F := fun i j o => z o (i, j)
  -- the bound by `P` and the residual `Y`
  have h1 : tensorRank T' ≤ Module.finrank F P + tensorRank Y := by
    refine tensorRank_le_finrank_add_tensorRank_of_flatThird_mem Y (q '' J) ?_ fun o => ?_
    · rintro _ ⟨t, -, rfl⟩
      exact ⟨fun i => D.a t (Fin.natAdd m i), fun j => D.b t (Fin.natAdd n j), fun i j => rfl⟩
    · rw [hsplit o, ← hyz o]
      have e : pp o + (y o + z o) = (pp o + y o) + z o := by abel
      rw [e]
      exact Submodule.add_mem_sup (P.add_mem (hppP o) (Submodule.mem_inf.mp (hy o)).1)
        (Submodule.subset_span ⟨o, rfl⟩)
  -- the flattening ranks of the residual
  have h₁Y : Y.flatFirst.rank ≤ Module.finrank F E := by
    rw [Matrix.rank_eq_finrank_span_cols]
    apply Submodule.finrank_mono
    rw [Submodule.span_le]
    rintro _ ⟨⟨j, o⟩, rfl⟩
    exact ((hmemEG (z o)).mp (hCEG (hz o))).1 j
  have h₂Y : Y.flatSecond.rank ≤ Module.finrank F G := by
    rw [Matrix.rank_eq_finrank_span_cols]
    apply Submodule.finrank_mono
    rw [Submodule.span_le]
    rintro _ ⟨⟨o, i⟩, rfl⟩
    exact ((hmemEG (z o)).mp (hCEG (hz o))).2 i
  have h₃Y : Y.flatThird.rank = Module.finrank F (Submodule.span F (Set.range z)) := by
    rw [Matrix.rank_eq_finrank_span_row]
    rfl
  have h2 := tensorRank_add_three_le_rank_flatThird_add hE₂ hE₃ hG₂ hG₃ h₁Y h₂Y
  -- the span of the residual slices meets `P` only in zero
  have hU : Module.finrank F (Submodule.span F (Set.range z)) + Module.finrank F P ≤
      Module.finrank F ↥(S ⊔ P) := by
    have hUC : Submodule.span F (Set.range z) ≤ C :=
      Submodule.span_le.mpr (by rintro _ ⟨o, rfl⟩; exact hz o)
    have hinf : Submodule.span F (Set.range z) ⊓ P = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨hxU, hxP⟩ := Submodule.mem_inf.mp hx
      have hxC := hUC hxU
      have hx' : x ∈ (P ⊓ EG) ⊓ C :=
        Submodule.mem_inf.mpr ⟨Submodule.mem_inf.mpr ⟨hxP, hCEG hxC⟩, hxC⟩
      rw [disjoint_iff.mp hdisj] at hx'
      exact hx'
    have hsupS : Submodule.span F (Set.range z) ⊔ P ≤ S ⊔ P := by
      apply sup_le _ le_sup_right
      rw [Submodule.span_le]
      rintro _ ⟨o, rfl⟩
      have e : z o = (fun p : Fin m' × Fin n' => T' p.1 p.2 o) - (pp o + y o) := by
        rw [hsplit o, ← hyz o]
        abel
      rw [SetLike.mem_coe, e]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.subset_span ⟨o, rfl⟩))
        (Submodule.mem_sup_right (P.add_mem (hppP o) (Submodule.mem_inf.mp (hy o)).1))
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span F (Set.range z)) P
    rw [hinf, finrank_bot, add_zero] at h3
    have h4 := Submodule.finrank_mono hsupS
    omega
  omega

/-! The flattening bound plus four in one mode. -/

/-- Let `T'` be a tensor whose rank is at most the rank of its third flattening plus four. Then the
rank of `T ⊕ T'` is the rank of `T` plus the rank of `T'`, for every tensor `T` over every field. -/
theorem tensorRank_directSum_of_tensorRank_le_rank_flatThird_add_four (T : Tensor m n k F)
    {T' : Tensor m' n' k' F} (h : tensorRank T' ≤ T'.flatThird.rank + 4) :
    tensorRank (T.directSum T') = tensorRank T + tensorRank T' := by
  classical
  apply le_antisymm (tensorRank_directSum_le T T')
  by_contra hlt
  push Not at hlt
  obtain ⟨D⟩ := hasDecomposition_tensorRank (T.directSum T')
  set r := tensorRank (T.directSum T') with hr
  let E := Submodule.span F ((fun t i => D.a t (Fin.natAdd m i)) ''
    {t | (fun j => D.b t (Fin.castAdd n' j)) ≠ 0})
  let G := Submodule.span F ((fun t j => D.b t (Fin.natAdd n j)) ''
    {t | (fun i => D.a t (Fin.castAdd m' i)) ≠ 0})
  let S := Submodule.span F (Set.range fun o (p : Fin m' × Fin n') => T' p.1 p.2 o)
  let q : Fin r → (Fin m' × Fin n' → F) :=
    fun t p => D.a t (Fin.natAdd m p.1) * D.b t (Fin.natAdd n p.2)
  let A := S ⊔ Submodule.span F (q '' {t | (fun j => D.b t (Fin.castAdd n' j)) = 0})
  let B := S ⊔ Submodule.span F (q '' {t | (fun i => D.a t (Fin.castAdd m' i)) = 0})
  let P := Submodule.span F (q '' {t | (fun i => D.a t (Fin.castAdd m' i)) = 0 ∨
    (fun j => D.b t (Fin.castAdd n' j)) = 0})
  have h1E : Module.finrank F E ≤ 1 → tensorRank T + Module.finrank F E + tensorRank T' ≤ r :=
    tensorRank_add_finrank_add_tensorRank_le_of_finrank_le_one T T' D
  have h1G : Module.finrank F G ≤ 1 →
      tensorRank T.swap + Module.finrank F G + tensorRank T'.swap ≤ r :=
    tensorRank_add_finrank_add_tensorRank_le_of_finrank_le_one T.swap T'.swap (swapDecomposition D)
  rw [tensorRank_swap, tensorRank_swap] at h1G
  have hK : tensorRank T + Module.finrank F E + Module.finrank F A ≤ r :=
    tensorRank_add_finrank_add_finrank_corner_le T T' D
  have hK' : tensorRank T + Module.finrank F G + Module.finrank F B ≤ r :=
    tensorRank_add_finrank_add_finrank_corner_le' T T' D
  have hSdim : Module.finrank F S = T'.flatThird.rank := (Matrix.rank_eq_finrank_span_row _).symm
  have hSA : Module.finrank F S ≤ Module.finrank F A := Submodule.finrank_mono le_sup_left
  have hSB : Module.finrank F S ≤ Module.finrank F B := Submodule.finrank_mono le_sup_left
  have hE2 : 2 ≤ Module.finrank F E := by
    by_contra hcon
    have := h1E (by omega)
    omega
  have hG2 : 2 ≤ Module.finrank F G := by
    by_contra hcon
    have := h1G (by omega)
    omega
  have hE3 : Module.finrank F E ≤ 3 := by omega
  have hG3 : Module.finrank F G ≤ 3 := by omega
  have hF6 : tensorRank T' + 3 ≤ Module.finrank F ↥(S ⊔ P) + Module.finrank F E +
      Module.finrank F G := tensorRank_add_three_le_finrank_sup_corner T T' D hE2 hE3 hG2 hG3
  have hF5 : Module.finrank F ↥(S ⊔ P) + Module.finrank F S ≤
      Module.finrank F A + Module.finrank F B := by
    have hle : S ⊔ P ≤ A ⊔ B := by
      apply sup_le (le_sup_left.trans le_sup_left)
      rw [Submodule.span_le]
      rintro _ ⟨t, ht | ht, rfl⟩
      · exact Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.subset_span ⟨t, ht, rfl⟩))
      · exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span ⟨t, ht, rfl⟩))
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq A B
    have h2 := Submodule.finrank_mono hle
    have h3 : Module.finrank F S ≤ Module.finrank F ↥(A ⊓ B) :=
      Submodule.finrank_mono (le_inf le_sup_left le_sup_left)
    omega
  omega

/-- Let `T'` be a tensor whose rank is at most the rank of its first flattening plus four. Then the
rank of `T ⊕ T'` is the rank of `T` plus the rank of `T'`, for every tensor `T` over every field. -/
theorem tensorRank_directSum_of_tensorRank_le_rank_flatFirst_add_four (T : Tensor m n k F)
    {T' : Tensor m' n' k' F} (h : tensorRank T' ≤ T'.flatFirst.rank + 4) :
    tensorRank (T.directSum T') = tensorRank T + tensorRank T' := by
  have hc := tensorRank_directSum_of_tensorRank_le_rank_flatThird_add_four T.cycle
    (T' := T'.cycle) (by rw [tensorRank_cycle]; exact h)
  rwa [← Tensor.directSum_cycle, tensorRank_cycle, tensorRank_cycle, tensorRank_cycle] at hc

/-- Let `T'` be a tensor whose rank is at most the rank of its second flattening plus four. Then
the rank of `T ⊕ T'` is the rank of `T` plus the rank of `T'`, for every tensor `T` over every
field. -/
theorem tensorRank_directSum_of_tensorRank_le_rank_flatSecond_add_four (T : Tensor m n k F)
    {T' : Tensor m' n' k' F} (h : tensorRank T' ≤ T'.flatSecond.rank + 4) :
    tensorRank (T.directSum T') = tensorRank T + tensorRank T' := by
  have hc := tensorRank_directSum_of_tensorRank_le_rank_flatThird_add_four T.cycle.cycle
    (T' := T'.cycle.cycle) (by rw [tensorRank_cycle, tensorRank_cycle]; exact h)
  rwa [← Tensor.directSum_cycle, ← Tensor.directSum_cycle, tensorRank_cycle, tensorRank_cycle,
    tensorRank_cycle, tensorRank_cycle, tensorRank_cycle, tensorRank_cycle] at hc

/-- Let `T'` be a tensor whose rank is at most the rank of one of its three flattenings plus four,
that is, whose rank exceeds its largest flattening rank by at most four. Then the rank of `T ⊕ T'`
is the rank of `T` plus the rank of `T'`, for every tensor `T` over every field. -/
theorem tensorRank_directSum_of_tensorRank_le_rank_flat_add_four (T : Tensor m n k F)
    {T' : Tensor m' n' k' F}
    (h : tensorRank T' ≤ T'.flatFirst.rank + 4 ∨ tensorRank T' ≤ T'.flatSecond.rank + 4 ∨
      tensorRank T' ≤ T'.flatThird.rank + 4) :
    tensorRank (T.directSum T') = tensorRank T + tensorRank T' := by
  rcases h with h | h | h
  · exact tensorRank_directSum_of_tensorRank_le_rank_flatFirst_add_four T h
  · exact tensorRank_directSum_of_tensorRank_le_rank_flatSecond_add_four T h
  · exact tensorRank_directSum_of_tensorRank_le_rank_flatThird_add_four T h

/-! Summands of rank eight. -/

/-- Let `T'` be a tensor of rank at most eight. Then the rank of `T ⊕ T'` is the rank of `T` plus
the rank of `T'`, for every tensor `T` over every field. -/
theorem tensorRank_directSum_of_tensorRank_le_eight (T : Tensor m n k F) {T' : Tensor m' n' k' F}
    (h : tensorRank T' ≤ 8) : tensorRank (T.directSum T') = tensorRank T + tensorRank T' := by
  by_cases hbig : 4 ≤ T'.flatFirst.rank ∨ 4 ≤ T'.flatSecond.rank ∨ 4 ≤ T'.flatThird.rank
  · apply tensorRank_directSum_of_tensorRank_le_rank_flat_add_four T
    omega
  push Not at hbig
  obtain ⟨b₁, b₂, b₃⟩ := hbig
  exact tensorRank_directSum_of_tensorRank_le_six T
    (tensorRank_le_six_of_rank_flat_le_three (by omega) (by omega) (by omega))

/-- Let `T` be a tensor of rank at most eight. Then the rank of `T ⊕ T'` is the rank of `T` plus the
rank of `T'`, for every tensor `T'` over every field. -/
theorem tensorRank_directSum_of_tensorRank_le_eight_left {T : Tensor m n k F}
    (T' : Tensor m' n' k' F) (h : tensorRank T ≤ 8) :
    tensorRank (T.directSum T') = tensorRank T + tensorRank T' := by
  rw [← tensorRank_directSum_comm, tensorRank_directSum_of_tensorRank_le_eight T' h, add_comm]

/-- Additivity holds over every field whenever one of the two summands has rank at most eight. If
the smaller of the ranks of `T` and `T'` is at most eight, then the rank of `T ⊕ T'` is the rank of
`T` plus the rank of `T'`. -/
theorem tensorRank_directSum_of_min_le_eight (T : Tensor m n k F) (T' : Tensor m' n' k' F)
    (h : min (tensorRank T) (tensorRank T') ≤ 8) :
    tensorRank (T.directSum T') = tensorRank T + tensorRank T' := by
  rcases le_total (tensorRank T) (tensorRank T') with hle | hle
  · exact tensorRank_directSum_of_tensorRank_le_eight_left T' (by omega)
  · exact tensorRank_directSum_of_tensorRank_le_eight T (by omega)

/-- Additivity holds over every field whenever the ranks of the two summands add up to at most
seventeen. If `R(T) + R(T') ≤ 17`, then the rank of `T ⊕ T'` is `R(T) + R(T')`. -/
theorem tensorRank_directSum_of_add_le_seventeen (T : Tensor m n k F) (T' : Tensor m' n' k' F)
    (h : tensorRank T + tensorRank T' ≤ 17) :
    tensorRank (T.directSum T') = tensorRank T + tensorRank T' := by
  rcases le_total (tensorRank T) (tensorRank T') with hle | hle
  · exact tensorRank_directSum_of_tensorRank_le_eight_left T' (by omega)
  · exact tensorRank_directSum_of_tensorRank_le_eight T (by omega)

end Field

end OpenTanuki
