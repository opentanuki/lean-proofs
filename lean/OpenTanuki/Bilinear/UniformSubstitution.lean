import OpenTanuki.Bilinear.NaiveBounds

/-! The substitution method for bilinear maps, stated for every subspace. Let `f : M × N → P` be
bilinear over a field and concise in its first argument, and let
`f x y = ∑ t, a t x * b t y • c t` be a decomposition of length `R(f)`. The first factors `a t`
span the dual of `M`. Restricting the first argument to the common kernel `K` of `q` of them
removes those `q` terms, so `R(f|K) ≤ R(f) - q`, and `K` has codimension at most `q`.
Consequently a lower bound `s` on `R(f|K)` for every subspace `K` of codimension at most `q`
gives `R(f) ≥ s + q`.

The killed factors can be chosen inside a basis of the dual formed by first factors and away
from any one basis element. Given a nonzero linear form `φ`, the element `i₀` of such a basis
with `φ` nonzero on the dual vector of `i₀` is kept, so that `K` contains a vector `x` with
`φ x ≠ 0`. Then it suffices to bound `R(f|K)` for the subspaces `K` on which `φ` does not
vanish, for every `q < dim M`. Since the rank of a bilinear map is at least the rank of each of
its slices `f x`, a form `φ` such that `f x` has rank at least `s` whenever `φ x ≠ 0` gives
`R(f) ≥ s + q`. The same holds in the second argument. -/

namespace OpenTanuki

open Finset Module

variable {F : Type*} [Field F]
variable {M N P : Type*} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
  [AddCommGroup P] [Module F P] [Module.Finite F M] [Module.Finite F N] [Module.Finite F P]

private theorem bilinearRank_flip_le {M N : Type*} [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] [Module.Finite F M] [Module.Finite F N]
    (g : M →ₗ[F] N →ₗ[F] P) : bilinearRank g.flip ≤ bilinearRank g := by
  obtain ⟨a, b, c, h⟩ := exists_bilinearRank_sum g
  have hc := bilinearRank_le_of_sum (f := g.flip) univ b a c fun y x => by
    rw [LinearMap.flip_apply, h]
    exact sum_congr rfl fun i _ => by rw [mul_comm]
  simpa only [card_univ, Fintype.card_fin] using hc

/-- Exchanging the two arguments keeps the rank. -/
theorem bilinearRank_flip (f : M →ₗ[F] N →ₗ[F] P) : bilinearRank f.flip = bilinearRank f :=
  le_antisymm (bilinearRank_flip_le f)
    (by simpa only [LinearMap.flip_flip] using bilinearRank_flip_le f.flip)

/-- The rank of a bilinear map is at least the rank of each slice `f x`. -/
theorem finrank_range_apply_le_bilinearRank (f : M →ₗ[F] N →ₗ[F] P) (x : M) :
    finrank F (LinearMap.range (f x)) ≤ bilinearRank f := by
  obtain ⟨a, b, c, h⟩ := exists_bilinearRank_sum f
  have hle : LinearMap.range (f x) ≤ Submodule.span F (Set.range c) := by
    rintro _ ⟨y, rfl⟩
    rw [h]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact (Submodule.finrank_mono hle).trans
    ((finrank_range_le_card c).trans_eq (Fintype.card_fin _))

/-- A bilinear map with an injective slice `f x` has rank at least `dim N`. -/
theorem finrank_le_bilinearRank_of_injective_apply (f : M →ₗ[F] N →ₗ[F] P) (x : M)
    (hx : Function.Injective (f x)) : finrank F N ≤ bilinearRank f := by
  rw [← LinearMap.finrank_range_of_inj hx]
  exact finrank_range_apply_le_bilinearRank f x

/-- Killing the first factors of the terms in `S` restricts the first argument to a subspace of
codimension at most `|S|` on which `f` has rank at most the number of other terms. -/
private theorem restrict_kill {r : ℕ} (f : M →ₗ[F] N →ₗ[F] P) (a : Fin r → M →ₗ[F] F)
    (b : Fin r → N →ₗ[F] F) (c : Fin r → P) (h : ∀ x y, f x y = ∑ i, (a i x * b i y) • c i)
    (S : Finset (Fin r)) :
    let K := LinearMap.ker (LinearMap.pi fun i : S => a i)
    finrank F M ≤ finrank F K + S.card ∧ bilinearRank (f.comp K.subtype) + S.card ≤ r := by
  intro K
  constructor
  · change finrank F M ≤ finrank F (LinearMap.ker (LinearMap.pi fun i : S => a i)) + S.card
    have hrn := (LinearMap.pi fun i : S => a i).finrank_range_add_finrank_ker
    have hr : finrank F (LinearMap.range (LinearMap.pi fun i : S => a i)) ≤ S.card := by
      refine (Submodule.finrank_le _).trans ?_
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, le_refl]
    omega
  · have hk (x : K) (i : Fin r) (hi : i ∈ S) : a i x = 0 := by
      have hx := x.2
      rw [LinearMap.mem_ker] at hx
      exact congrFun hx ⟨i, hi⟩
    have hb := bilinearRank_le_of_sum (f := f.comp K.subtype) Sᶜ (fun i => (a i).comp K.subtype)
      b c fun x y => by
        change f x y = _
        rw [h]
        symm
        apply sum_subset (subset_univ Sᶜ)
        intro i _ hi
        have hiS : i ∈ S := by simpa only [mem_compl, not_not] using hi
        change (a i x * b i y) • c i = 0
        rw [hk x i hiS, zero_mul, zero_smul]
    rw [card_compl, Fintype.card_fin] at hb
    have hS : S.card ≤ r := by simpa only [card_univ, Fintype.card_fin] using card_le_univ S
    omega

/-- The substitution method for every subspace: if `f` is concise in its first argument and
`R(f|K) ≥ s` for every subspace `K` of codimension at most `q ≤ dim M`, then `R(f) ≥ s + q`. -/
theorem le_bilinearRank_of_forall_subspace (f : M →ₗ[F] N →ₗ[F] P)
    (hf : ∀ x, f x = 0 → x = 0) {q s : ℕ} (hq : q ≤ finrank F M)
    (h : ∀ K : Submodule F M, finrank F M ≤ finrank F K + q →
      s ≤ bilinearRank (f.comp K.subtype)) :
    s + q ≤ bilinearRank f := by
  classical
  obtain ⟨a, b, c, hsum⟩ := exists_bilinearRank_sum f
  obtain ⟨u, -, hu, -, -⟩ := exists_eval_basis_in (univ : Finset (Fin (bilinearRank f))) a
    (fun x hx => hf x (LinearMap.ext fun y => by
      rw [hsum, LinearMap.zero_apply]
      exact sum_eq_zero fun i _ => by rw [hx i (mem_univ i), zero_mul, zero_smul]))
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := u) (n := q) (by omega)
  obtain ⟨hdim, hrank⟩ := restrict_kill f a b c hsum S
  have hs := h _ (hS ▸ hdim)
  omega

/-- The substitution method avoiding a hyperplane: if `f` is concise in its first argument,
`φ` is a nonzero linear form, and `R(f|K) ≥ s` for every subspace `K` of codimension at most
`q < dim M` that contains a vector `x` with `φ x ≠ 0`, then `R(f) ≥ s + q`. -/
theorem le_bilinearRank_of_forall_subspace_not_le_ker (f : M →ₗ[F] N →ₗ[F] P)
    (hf : ∀ x, f x = 0 → x = 0) (φ : M →ₗ[F] F) (hφ : φ ≠ 0) {q s : ℕ}
    (hq : q < finrank F M)
    (h : ∀ K : Submodule F M, finrank F M ≤ finrank F K + q → (∃ x ∈ K, φ x ≠ 0) →
      s ≤ bilinearRank (f.comp K.subtype)) :
    s + q ≤ bilinearRank f := by
  classical
  obtain ⟨a, b, c, hsum⟩ := exists_bilinearRank_sum f
  obtain ⟨u, -, hu, e, he⟩ := exists_eval_basis_in (univ : Finset (Fin (bilinearRank f))) a
    (fun x hx => hf x (LinearMap.ext fun y => by
      rw [hsum, LinearMap.zero_apply]
      exact sum_eq_zero fun i _ => by rw [hx i (mem_univ i), zero_mul, zero_smul]))
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : u, φ (e.symm (Pi.single i₀ 1)) ≠ 0 := by
    by_contra! hz
    apply hφ
    apply LinearMap.ext
    intro x
    rw [← e.symm_apply_apply x, ← (Pi.basisFun F u).sum_repr (e x)]
    simp only [map_sum, map_smul, Pi.basisFun_apply, hz, smul_zero, sum_const_zero,
      LinearMap.zero_apply]
  have hcard : q ≤ (u.erase i₀).card := by
    rw [card_erase_of_mem i₀.2]
    omega
  obtain ⟨S, hSu, hS⟩ := exists_subset_card_eq hcard
  obtain ⟨hdim, hrank⟩ := restrict_kill f a b c hsum S
  have hx : e.symm (Pi.single i₀ 1) ∈ LinearMap.ker (LinearMap.pi fun i : S => a i) := by
    rw [LinearMap.mem_ker]
    funext i
    have hiu : (i : Fin (bilinearRank f)) ∈ u := mem_of_mem_erase (hSu i.2)
    have hne : (⟨i, hiu⟩ : u) ≠ i₀ := fun hh => by
      have h' := hSu i.2
      rw [← hh] at h'
      exact (notMem_erase _ _) h'
    simp only [LinearMap.pi_apply, Pi.zero_apply]
    rw [← he (e.symm (Pi.single i₀ 1)) ⟨i, hiu⟩, e.apply_symm_apply, Pi.single_eq_of_ne hne]
  have hs := h _ (hS ▸ hdim) ⟨_, hx, hi₀⟩
  omega

/-- The slice bound after substitution: if `f` is concise in its first argument, `φ` is a nonzero
linear form, and the slice `f x` has rank at least `s` whenever `φ x ≠ 0`, then
`R(f) ≥ s + q` for every `q < dim M`, in particular `R(f) ≥ s + dim M - 1`. -/
theorem le_bilinearRank_of_slice (f : M →ₗ[F] N →ₗ[F] P) (hf : ∀ x, f x = 0 → x = 0)
    (φ : M →ₗ[F] F) (hφ : φ ≠ 0) {q s : ℕ} (hq : q < finrank F M)
    (h : ∀ x, φ x ≠ 0 → s ≤ finrank F (LinearMap.range (f x))) :
    s + q ≤ bilinearRank f := by
  refine le_bilinearRank_of_forall_subspace_not_le_ker f hf φ hφ hq fun K _ ⟨x, hxK, hx⟩ => ?_
  exact (h x hx).trans (finrank_range_apply_le_bilinearRank (f.comp K.subtype) ⟨x, hxK⟩)

/-- The slice bound with an injective slice: if `f` is concise in its first argument, `φ` is a
nonzero linear form, and `f x` is injective whenever `φ x ≠ 0`, then
`R(f) ≥ dim N + q` for every `q < dim M`. -/
theorem le_bilinearRank_of_injective_slice (f : M →ₗ[F] N →ₗ[F] P)
    (hf : ∀ x, f x = 0 → x = 0) (φ : M →ₗ[F] F) (hφ : φ ≠ 0) {q : ℕ} (hq : q < finrank F M)
    (h : ∀ x, φ x ≠ 0 → Function.Injective (f x)) :
    finrank F N + q ≤ bilinearRank f :=
  le_bilinearRank_of_slice f hf φ hφ hq fun x hx => (LinearMap.finrank_range_of_inj (h x hx)).ge

/-- The other flattening after substitution: if `f` is concise in its first argument and every
nonzero `y` gives a map `x ↦ f x y` of rank greater than `q ≤ dim M`, then `R(f) ≥ dim N + q`.
The restriction to a subspace of codimension at most `q` keeps `y ↦ f · y` injective. -/
theorem le_bilinearRank_of_rank_flip (f : M →ₗ[F] N →ₗ[F] P) (hf : ∀ x, f x = 0 → x = 0)
    {q : ℕ} (hq : q ≤ finrank F M)
    (h : ∀ y, y ≠ 0 → q < finrank F (LinearMap.range (f.flip y))) :
    finrank F N + q ≤ bilinearRank f := by
  refine le_bilinearRank_of_forall_subspace f hf hq fun K hK => ?_
  refine finrank_le_bilinearRank_of_injective_flip _ ((injective_iff_map_eq_zero _).mpr ?_)
  intro y hy
  by_contra hne
  have hle : K ≤ LinearMap.ker (f.flip y) := by
    intro x hx
    have := LinearMap.congr_fun hy ⟨x, hx⟩
    simpa only [LinearMap.flip_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      LinearMap.zero_apply, LinearMap.mem_ker] using this
  have h1 := Submodule.finrank_mono hle
  have h2 := (f.flip y).finrank_range_add_finrank_ker
  have h3 := h y hne
  omega

/-! ### The second argument -/

/-- The substitution method for every subspace of the second argument. -/
theorem le_bilinearRank_of_forall_subspace_right (f : M →ₗ[F] N →ₗ[F] P)
    (hf : ∀ y, f.flip y = 0 → y = 0) {q s : ℕ} (hq : q ≤ finrank F N)
    (h : ∀ K : Submodule F N, finrank F N ≤ finrank F K + q →
      s ≤ bilinearRank (f.compl₂ K.subtype)) :
    s + q ≤ bilinearRank f := by
  rw [← bilinearRank_flip f]
  refine le_bilinearRank_of_forall_subspace f.flip hf hq fun K hK => ?_
  rw [← bilinearRank_flip (f.flip.comp K.subtype)]
  exact h K hK

/-- The substitution method in the second argument avoiding a hyperplane. -/
theorem le_bilinearRank_of_forall_subspace_not_le_ker_right (f : M →ₗ[F] N →ₗ[F] P)
    (hf : ∀ y, f.flip y = 0 → y = 0) (φ : N →ₗ[F] F) (hφ : φ ≠ 0) {q s : ℕ}
    (hq : q < finrank F N)
    (h : ∀ K : Submodule F N, finrank F N ≤ finrank F K + q → (∃ y ∈ K, φ y ≠ 0) →
      s ≤ bilinearRank (f.compl₂ K.subtype)) :
    s + q ≤ bilinearRank f := by
  rw [← bilinearRank_flip f]
  refine le_bilinearRank_of_forall_subspace_not_le_ker f.flip hf φ hφ hq fun K hK hy => ?_
  rw [← bilinearRank_flip (f.flip.comp K.subtype)]
  exact h K hK hy

/-- The slice bound in the second argument: if `f` is concise in its second argument, `φ` is a
nonzero linear form on `N`, and the slice `x ↦ f x y` has rank at least `s` whenever
`φ y ≠ 0`, then `R(f) ≥ s + q` for every `q < dim N`. -/
theorem le_bilinearRank_of_slice_right (f : M →ₗ[F] N →ₗ[F] P)
    (hf : ∀ y, f.flip y = 0 → y = 0) (φ : N →ₗ[F] F) (hφ : φ ≠ 0) {q s : ℕ}
    (hq : q < finrank F N) (h : ∀ y, φ y ≠ 0 → s ≤ finrank F (LinearMap.range (f.flip y))) :
    s + q ≤ bilinearRank f := by
  rw [← bilinearRank_flip f]
  exact le_bilinearRank_of_slice f.flip hf φ hφ hq h

/-- The slice bound in the second argument with an injective slice. -/
theorem le_bilinearRank_of_injective_slice_right (f : M →ₗ[F] N →ₗ[F] P)
    (hf : ∀ y, f.flip y = 0 → y = 0) (φ : N →ₗ[F] F) (hφ : φ ≠ 0) {q : ℕ}
    (hq : q < finrank F N) (h : ∀ y, φ y ≠ 0 → Function.Injective (f.flip y)) :
    finrank F M + q ≤ bilinearRank f := by
  rw [← bilinearRank_flip f]
  exact le_bilinearRank_of_injective_slice f.flip hf φ hφ hq h

/-- The other flattening after substitution in the second argument: if `f` is concise in its second
argument and every nonzero `x` gives a map `f x` of rank greater than `q ≤ dim N`, then
`R(f) ≥ dim M + q`. -/
theorem le_bilinearRank_of_rank_apply (f : M →ₗ[F] N →ₗ[F] P) (hf : ∀ y, f.flip y = 0 → y = 0)
    {q : ℕ} (hq : q ≤ finrank F N) (h : ∀ x, x ≠ 0 → q < finrank F (LinearMap.range (f x))) :
    finrank F M + q ≤ bilinearRank f := by
  rw [← bilinearRank_flip f]
  exact le_bilinearRank_of_rank_flip f.flip hf hq fun x hx => by
    rw [LinearMap.flip_flip]
    exact h x hx

end OpenTanuki
