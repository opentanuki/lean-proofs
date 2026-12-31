import Catalogue.Maps.MatrixMultiplicationOneLayerBoundary
import Catalogue.RankHelpers.FiniteInstances
import Catalogue.RankHelpers.MoreInstances
import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Bilinear.UniformSubstitution
import OpenTanuki.Catalogue.StructuredMatMul

/-! Over every field, the one-layer boundary of `⟨5, 5, 6⟩` without its corner term has tensor rank `67`. The upper bound uses the `66` products for the corner coefficient `1` (a recursive gadget on `4` triples of the last row and column) and one product `αβ` that removes the corner term. For the lower bound, substitution removes `16` terms for the core block of the first factor, `20` for the core block of the second factor and `20` for the core outputs, whatever the corrections. The remaining map has an injective second flattening of dimension `10`, and the `(0, 5)` output of its slice at `x_0` is a linear form on the second factor that vanishes at every slice of rank at most one (this uses `a ≥ 2` and the missing corner term) but not at `β`; so one more term is needed. -/

namespace MatrixAlgebras.R000609
open OpenTanuki Catalogue Module Finset SparseDecomposition

section Generic

variable {F : Type*} [Field F]
variable {M N P : Type*} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
  [AddCommGroup P] [Module F P] [Module.Finite F M] [Module.Finite F N] [Module.Finite F P]

/-- Substitution in the first argument: if `f` is concise on the image of `ι`, then some linear
correction `p` into the domain of `ι` removes `dim V` terms. -/
theorem subst_first (f : M →ₗ[F] N →ₗ[F] P) {V : Type*} [AddCommGroup V] [Module F V]
    [Module.Finite F V] (ι : V →ₗ[F] M) (hι : ∀ v, f (ι v) = 0 → v = 0) :
    ∃ p : M →ₗ[F] V,
      bilinearRank (f ∘ₗ (LinearMap.id - ι ∘ₗ p)) + finrank F V ≤ bilinearRank f := by
  classical
  obtain ⟨a, b, c, h⟩ := exists_bilinearRank_sum f
  have hker : ∀ v, (∀ i ∈ (univ : Finset (Fin (bilinearRank f))), (a i ∘ₗ ι) v = 0) →
      v = 0 := by
    intro v hv
    apply hι
    ext y
    rw [h, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun i _ => by
      rw [show (a i) (ι v) = 0 from hv i (mem_univ i), zero_mul, zero_smul]
  obtain ⟨s, -, hcard, e, he⟩ := exists_eval_basis_in univ (fun i => a i ∘ₗ ι) hker
  let p : M →ₗ[F] V := e.symm.toLinearMap ∘ₗ LinearMap.pi (fun i : s => a i)
  have hp : ∀ x, ∀ i ∈ s, a i (x - ι (p x)) = 0 := by
    intro x i hi
    have h1 := he (p x) ⟨i, hi⟩
    simp only [p, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, LinearMap.pi_apply] at h1
    rw [map_sub, sub_eq_zero]
    exact h1
  have hsum : ∀ x y, (f ∘ₗ (LinearMap.id - ι ∘ₗ p)) x y =
      ∑ i ∈ univ \ s, ((a i ∘ₗ (LinearMap.id - ι ∘ₗ p)) x * b i y) • c i := by
    intro x y
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    rw [h, ← Finset.sum_sdiff (subset_univ s)]
    rw [Finset.sum_eq_zero (s := s) (fun i hi => by rw [hp x i hi, zero_mul, zero_smul]),
      add_zero]
  have hle := bilinearRank_le_of_sum (univ \ s) _ b c hsum
  have hs : s.card ≤ bilinearRank f := (card_le_univ s).trans (by simp)
  rw [card_sdiff_of_subset (subset_univ s), card_univ, Fintype.card_fin] at hle
  exact ⟨p, by omega⟩

/-- Substitution in the second argument. -/
theorem subst_second (f : M →ₗ[F] N →ₗ[F] P) {V : Type*} [AddCommGroup V] [Module F V]
    [Module.Finite F V] (ι : V →ₗ[F] N) (hι : ∀ v, f.flip (ι v) = 0 → v = 0) :
    ∃ q : N →ₗ[F] V,
      bilinearRank (f.compl₂ (LinearMap.id - ι ∘ₗ q)) + finrank F V ≤ bilinearRank f := by
  obtain ⟨q, hq⟩ := subst_first f.flip ι hι
  refine ⟨q, ?_⟩
  have e : (f.flip ∘ₗ (LinearMap.id - ι ∘ₗ q)).flip = f.compl₂ (LinearMap.id - ι ∘ₗ q) := by
    ext x y
    rfl
  rw [← e, bilinearRank_flip, ← bilinearRank_flip f]
  exact hq

/-- Substitution in the output: if the values of `f` cover `W` under `Φ`, then some linear map
`π`, the identity on the kernel of `Φ`, removes `dim W` terms. -/
theorem subst_output (f : M →ₗ[F] N →ₗ[F] P) {W : Type*} [AddCommGroup W] [Module F W]
    [Module.Finite F W] (Φ : P →ₗ[F] W)
    (hΦ : ∀ w, w ∈ Submodule.span F (Set.range fun xy : M × N => Φ (f xy.1 xy.2))) :
    ∃ π : P →ₗ[F] P, (∀ z, Φ z = 0 → π z = z) ∧
      bilinearRank (f.compr₂ π) + finrank F W ≤ bilinearRank f := by
  classical
  obtain ⟨a, b, c, h⟩ := exists_bilinearRank_sum f
  have hspan : Submodule.span F ((fun i => Φ (c i)) '' (univ : Finset (Fin (bilinearRank f))))
      = ⊤ := by
    rw [eq_top_iff]
    intro w _
    refine (Submodule.span_le.mpr ?_) (hΦ w)
    rintro _ ⟨⟨x, y⟩, rfl⟩
    simp only
    rw [h, map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, by simp, rfl⟩)
  obtain ⟨s, -, B, hB⟩ := exists_basis_in univ (fun i => Φ (c i)) hspan
  let π : P →ₗ[F] P := LinearMap.id - ∑ i : s, ((B.coord i) ∘ₗ Φ).smulRight (c i)
  have hπc : ∀ i ∈ s, π (c i) = 0 := by
    intro i hi
    simp only [π, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.sum_apply,
      LinearMap.smulRight_apply, LinearMap.comp_apply]
    rw [show Φ (c i) = B ⟨i, hi⟩ from (hB ⟨i, hi⟩).symm, Finset.sum_eq_single ⟨i, hi⟩]
    · simp
    · intro j _ hj
      rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, ite_eq_right_iff.mpr
        (fun e => absurd e.symm hj), zero_smul]
    · intro h'
      exact absurd (mem_univ _) h'
  have hπz : ∀ z, Φ z = 0 → π z = z := by
    intro z hz
    simp [π, hz]
  refine ⟨π, hπz, ?_⟩
  have hsum : ∀ x y, (f.compr₂ π) x y = ∑ i ∈ univ \ s, (a i x * b i y) • π (c i) := by
    intro x y
    rw [LinearMap.compr₂_apply, h, map_sum, ← Finset.sum_sdiff (subset_univ s)]
    rw [Finset.sum_eq_zero (s := s) (fun i hi => by rw [map_smul, hπc i hi, smul_zero]),
      add_zero]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  have hle := bilinearRank_le_of_sum (univ \ s) a b (fun i => π (c i)) hsum
  have hW : finrank F W = s.card := by
    rw [finrank_eq_card_basis B]
    simp
  have hs : s.card ≤ bilinearRank f := (card_le_univ s).trans (by simp)
  rw [card_sdiff_of_subset (subset_univ s), card_univ, Fintype.card_fin] at hle
  exact by omega

/-- If no nonzero `y` has `f x y = 0` for every `x`, and a linear form `θ` vanishes at every `y`
whose slice `x ↦ f x y` has rank at most one but not at `y₀`, then the rank of `f` exceeds the
dimension of `N`. -/
theorem succ_finrank_le_of_slices (f : M →ₗ[F] N →ₗ[F] P) (hf : Function.Injective f.flip)
    (θ : N →ₗ[F] F) (y₀ : N) (hy₀ : θ y₀ ≠ 0)
    (hθ : ∀ y (φ : M →ₗ[F] F) (c : P), (∀ x, f x y = φ x • c) → θ y = 0) :
    finrank F N + 1 ≤ bilinearRank f := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨a, b, c, h⟩ := exists_bilinearRank_sum f
  let B : N →ₗ[F] (Fin (bilinearRank f) → F) := LinearMap.pi b
  have hB : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    rw [LinearMap.mem_ker] at hy
    have hby : ∀ i, b i y = 0 := fun i => congrFun hy i
    apply hf
    rw [map_zero]
    ext x
    rw [LinearMap.flip_apply, h, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [hby i, mul_zero, zero_smul]
  have hle : finrank F N ≤ bilinearRank f := by
    have := LinearMap.finrank_le_finrank_of_injective hB
    simpa using this
  have hBs : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp; omega)).mp hB
  let e := LinearEquiv.ofBijective B ⟨hB, hBs⟩
  have he : ∀ y i, e y i = b i y := fun y i => rfl
  have hdual : ∀ t i, b i (e.symm (Pi.single t 1)) = if i = t then 1 else 0 := by
    intro t i
    rw [← he, LinearEquiv.apply_symm_apply, Pi.single_apply]
  have ht : ∀ t, θ (e.symm (Pi.single t 1)) = 0 := by
    intro t
    refine hθ _ (a t) (c t) fun x => ?_
    rw [h, Finset.sum_eq_single t]
    · rw [hdual, ite_eq_left rfl, mul_one]
    · intro i _ hi
      rw [hdual, ite_eq_right hi, mul_zero, zero_smul]
    · intro h'
      exact absurd (Finset.mem_univ t) h'
  have hy : y₀ = ∑ t, b t y₀ • e.symm (Pi.single t 1) := by
    apply e.injective
    rw [map_sum]
    funext i
    rw [he, Finset.sum_apply, Finset.sum_eq_single i]
    · rw [map_smul, LinearEquiv.apply_symm_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
        mul_one]
    · intro t _ hti
      rw [map_smul, LinearEquiv.apply_symm_apply, Pi.smul_apply, Pi.single_eq_of_ne' hti,
        smul_zero]
    · intro h'
      exact absurd (Finset.mem_univ i) h'
  apply hy₀
  rw [hy, map_sum]
  exact Finset.sum_eq_zero fun t _ => by rw [map_smul, ht, smul_zero]

end Generic

section OneLayer

variable {F : Type*} [Field F]

/-- The coefficient of `x_ij y_jk` in the output `z_ik` of the one-layer boundary. -/
def cf (a b c : ℕ) (lam : F) (i : Fin (a + 1)) (j : Fin (b + 1)) (k : Fin (c + 1)) : F :=
  if (i : ℕ) < a ∧ (j : ℕ) < b ∧ (k : ℕ) < c then 0
  else if (i : ℕ) = a ∧ (j : ℕ) = b ∧ (k : ℕ) = c then lam else 1

variable (a b c : ℕ) (lam : F)

theorem ol_apply (x : Fin ((a + 1) * (b + 1)) → F) (y : Fin ((b + 1) * (c + 1)) → F)
    (i : Fin (a + 1)) (k : Fin (c + 1)) :
    tensorBilin (Tensor.oneLayerBoundary F a b c lam) x y (finProdFinEquiv (i, k)) =
      ∑ j : Fin (b + 1), cf a b c lam i j k * x (finProdFinEquiv (i, j)) *
        y (finProdFinEquiv (j, k)) := by
  simp only [tensorBilin, LinearMap.mk₂_apply, Tensor.eval]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Fintype.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Fintype.sum_eq_single j]
    · rw [Fintype.sum_eq_single k]
      · simp [Tensor.oneLayerBoundary, cf]
      · intro k' hk'
        simp [Tensor.oneLayerBoundary, hk']
    · intro j' hj'
      refine Finset.sum_eq_zero fun k' _ => ?_
      simp [Tensor.oneLayerBoundary, Ne.symm hj']
  · intro i' hi'
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun t _ => ?_
    simp [Tensor.oneLayerBoundary, hi']

variable {a b c lam}

@[simp] theorem last_eq_castSucc_iff {n : ℕ} (j : Fin n) : Fin.last n = j.castSucc ↔ False :=
  ⟨fun h => Fin.castSucc_ne_last j h.symm, False.elim⟩

@[simp] theorem castSucc_eq_last_iff {n : ℕ} (j : Fin n) : j.castSucc = Fin.last n ↔ False :=
  ⟨fun h => Fin.castSucc_ne_last j h, False.elim⟩

@[simp] theorem cf_ccc (i : Fin a) (j : Fin b) (k : Fin c) :
    cf a b c lam i.castSucc j.castSucc k.castSucc = 0 := by
  simp [cf, i.isLt, j.isLt, k.isLt]

@[simp] theorem cf_ccl (i : Fin a) (j : Fin b) :
    cf a b c lam i.castSucc j.castSucc (Fin.last c) = 1 := by
  have := i.isLt
  simp only [cf, Fin.val_castSucc, Fin.val_last]
  split_ifs <;> first | rfl | (exfalso; omega)

@[simp] theorem cf_clx (i : Fin a) (k : Fin (c + 1)) :
    cf a b c lam i.castSucc (Fin.last b) k = 1 := by
  have := i.isLt
  simp only [cf, Fin.val_castSucc, Fin.val_last]
  split_ifs <;> first | rfl | (exfalso; omega)

@[simp] theorem cf_lcx (j : Fin b) (k : Fin (c + 1)) :
    cf a b c lam (Fin.last a) j.castSucc k = 1 := by
  have := j.isLt
  simp only [cf, Fin.val_castSucc, Fin.val_last]
  split_ifs <;> first | rfl | (exfalso; omega)

@[simp] theorem cf_llc (k : Fin c) :
    cf a b c lam (Fin.last a) (Fin.last b) k.castSucc = 1 := by
  have := k.isLt
  simp only [cf, Fin.val_castSucc, Fin.val_last]
  split_ifs <;> first | rfl | (exfalso; omega)

@[simp] theorem cf_lll : cf a b c lam (Fin.last a) (Fin.last b) (Fin.last c) = lam := by
  simp [cf]

variable (F) in
/-- The coordinates of the core block `(i, j)` with `i < m`, `j < n`, extended by zero. -/
noncomputable def core (m n : ℕ) : (Fin m × Fin n → F) →ₗ[F] (Fin ((m + 1) * (n + 1)) → F) :=
  Function.ExtendByZero.linearMap F F fun p => finProdFinEquiv (p.1.castSucc, p.2.castSucc)

theorem core_inj (m n : ℕ) : Function.Injective
    (fun p : Fin m × Fin n => finProdFinEquiv (p.1.castSucc, p.2.castSucc)) := by
  intro p p' h
  simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, Fin.castSucc_inj] at h
  exact Prod.ext h.1 h.2

@[simp] theorem core_cc {m n : ℕ} (v : Fin m × Fin n → F) (i : Fin m) (j : Fin n) :
    core F m n v (finProdFinEquiv (i.castSucc, j.castSucc)) = v (i, j) := by
  simp only [core, Function.ExtendByZero.linearMap_apply]
  exact (core_inj m n).extend_apply v 0 (i, j)

@[simp] theorem core_lx {m n : ℕ} (v : Fin m × Fin n → F) (j : Fin (n + 1)) :
    core F m n v (finProdFinEquiv (Fin.last m, j)) = 0 := by
  simp only [core, Function.ExtendByZero.linearMap_apply]
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨p, hp⟩
  simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at hp
  exact Fin.castSucc_ne_last _ hp.1

@[simp] theorem core_xl {m n : ℕ} (v : Fin m × Fin n → F) (i : Fin (m + 1)) :
    core F m n v (finProdFinEquiv (i, Fin.last n)) = 0 := by
  simp only [core, Function.ExtendByZero.linearMap_apply]
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨p, hp⟩
  simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at hp
  exact Fin.castSucc_ne_last _ hp.2

variable (F) in
/-- The basis vector at the entry `(i, j)`. -/
noncomputable def ev {m n : ℕ} (i : Fin (m + 1)) (j : Fin (n + 1)) : Fin ((m + 1) * (n + 1)) → F :=
  Pi.single (finProdFinEquiv (i, j)) 1

@[simp] theorem ev_apply {m n : ℕ} (i i' : Fin (m + 1)) (j j' : Fin (n + 1)) :
    ev F i j (finProdFinEquiv (i', j')) = if i' = i ∧ j' = j then 1 else 0 := by
  simp only [ev, Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]

variable (a b c lam)


/-- Over every field, the one-layer boundary of `⟨a+1, b+1, c+1⟩` without its corner term has
rank at least `ab + bc + ca + b + c + 2` when `a ≥ 2`. -/
theorem lower0 (ha : 2 ≤ a) :
    a * b + b * c + a * c + (b + c + 2) ≤
      bilinearRank (tensorBilin (Tensor.oneLayerBoundary F a b c (0 : F))) := by
  set f := tensorBilin (Tensor.oneLayerBoundary F a b c (0 : F)) with hf
  -- substitution for the core block `X₀` of the first factor
  obtain ⟨p, hp⟩ := subst_first f (core F a b) (by
    intro v hv
    funext ⟨i, j⟩
    have h := congrFun (LinearMap.congr_fun hv (ev F j.castSucc (Fin.last c)))
      (finProdFinEquiv (i.castSucc, Fin.last c))
    rw [hf, ol_apply, Fin.sum_univ_castSucc] at h
    simpa [Fin.castSucc_inj] using h)
  set f1 := f ∘ₗ (LinearMap.id - core F a b ∘ₗ p) with hf1
  -- substitution for the core block `Y₀` of the second factor
  obtain ⟨q, hq⟩ := subst_second f1 (core F b c) (by
    intro v hv
    funext ⟨j, k⟩
    have h := congrFun (LinearMap.congr_fun hv (ev F (Fin.last a) j.castSucc))
      (finProdFinEquiv (Fin.last a, k.castSucc))
    simp only [hf1, LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, LinearMap.zero_apply, Pi.zero_apply] at h
    rw [hf, ol_apply, Fin.sum_univ_castSucc] at h
    simpa [Fin.castSucc_inj] using h)
  set f2 := f1.compl₂ (LinearMap.id - core F b c ∘ₗ q) with hf2
  have f2_apply : ∀ x y i k, f2 x y (finProdFinEquiv (i, k)) =
      ∑ j : Fin (b + 1), cf a b c (0 : F) i j k *
        (x (finProdFinEquiv (i, j)) - core F a b (p x) (finProdFinEquiv (i, j))) *
        (y (finProdFinEquiv (j, k)) - core F b c (q y) (finProdFinEquiv (j, k))) := by
    intro x y i k
    simp only [hf2, hf1, LinearMap.compl₂_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply]
    rw [hf, ol_apply]
    rfl
  -- substitution for the outputs `z_ik` with `i < a`, `k < c`
  let Φ : (Fin ((a + 1) * (c + 1)) → F) →ₗ[F] (Fin a × Fin c → F) :=
    LinearMap.pi fun p : Fin a × Fin c => LinearMap.proj (finProdFinEquiv (p.1.castSucc, p.2.castSucc))
  obtain ⟨π, hπ, hr⟩ := subst_output f2 Φ (by
    intro w
    have hw : w = ∑ t, w t • Pi.single t (1 : F) := by
      funext t
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hw]
    refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨(ev F t.1.castSucc (Fin.last b), ev F (Fin.last b) t.2.castSucc), ?_⟩
    funext ⟨i, k⟩
    simp only [Φ, LinearMap.pi_apply, LinearMap.proj_apply]
    rw [f2_apply, Fin.sum_univ_castSucc]
    simp only [Pi.single_apply, Prod.ext_iff]
    simp [Fin.castSucc_inj]
    by_cases h1 : i = t.1 <;> by_cases h2 : k = t.2 <;> simp [h1, h2])
  set f3 := f2.compr₂ π with hf3
  -- the remaining map keeps the second flattening of dimension `b + c + 1`
  let sJ : Fin b ⊕ Fin c ⊕ Unit → Fin ((b + 1) * (c + 1)) := fun t => match t with
    | Sum.inl j => finProdFinEquiv (j.castSucc, Fin.last c)
    | Sum.inr (Sum.inl k) => finProdFinEquiv (Fin.last b, k.castSucc)
    | Sum.inr (Sum.inr _) => finProdFinEquiv (Fin.last b, Fin.last c)
  have sJ_inj : Function.Injective sJ := by
    rintro (j | k | ⟨⟩) (j' | k' | ⟨⟩) h <;>
      simp [sJ, Fin.castSucc_inj, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm] at h ⊢ <;>
      exact h
  let J := Function.ExtendByZero.linearMap F F sJ
  have J_apply : ∀ w t, J w (sJ t) = w t := fun w t => sJ_inj.extend_apply w 0 t
  have hJ : Function.Injective (f3.compl₂ J).flip := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hw' : ∀ x, π (f2 x (J w)) = 0 := fun x => LinearMap.congr_fun hw x
    have key : ∀ x, Φ (f2 x (J w)) = 0 → f2 x (J w) = 0 := fun x h0 => by
      rw [← hπ _ h0]
      exact hw' x
    have hJw1 : ∀ j : Fin b, J w (finProdFinEquiv (j.castSucc, Fin.last c)) = w (Sum.inl j) :=
      fun j => J_apply w (Sum.inl j)
    have hJw2 : ∀ k : Fin c, J w (finProdFinEquiv (Fin.last b, k.castSucc)) =
        w (Sum.inr (Sum.inl k)) := fun k => J_apply w (Sum.inr (Sum.inl k))
    have hJw3 : J w (finProdFinEquiv (Fin.last b, Fin.last c)) = w (Sum.inr (Sum.inr ())) :=
      J_apply w (Sum.inr (Sum.inr ()))
    -- the coordinates `w_j`
    have h1 : ∀ j, w (Sum.inl j) = 0 := by
      intro j
      have h0 := key (ev F (Fin.last a) j.castSucc) (by
        funext ⟨i, k⟩
        simp only [Φ, LinearMap.pi_apply, LinearMap.proj_apply, Pi.zero_apply]
        rw [f2_apply, Fin.sum_univ_castSucc]
        simp)
      have h := congrFun h0 (finProdFinEquiv (Fin.last a, Fin.last c))
      rw [f2_apply, Fin.sum_univ_castSucc] at h
      simpa [Fin.castSucc_inj, hJw1] using h
    -- the coordinates `v_k`
    have h2 : ∀ k, w (Sum.inr (Sum.inl k)) = 0 := by
      intro k
      have h0 := key (ev F (Fin.last a) (Fin.last b)) (by
        funext ⟨i, k'⟩
        simp only [Φ, LinearMap.pi_apply, LinearMap.proj_apply, Pi.zero_apply]
        rw [f2_apply, Fin.sum_univ_castSucc]
        simp)
      have h := congrFun h0 (finProdFinEquiv (Fin.last a, k.castSucc))
      rw [f2_apply, Fin.sum_univ_castSucc] at h
      simpa [Fin.castSucc_inj, hJw2] using h
    -- the coordinate `β`
    have h3 : w (Sum.inr (Sum.inr ())) = 0 := by
      let i0 : Fin a := ⟨0, by omega⟩
      have h0 := key (ev F i0.castSucc (Fin.last b)) (by
        funext ⟨i, k'⟩
        simp only [Φ, LinearMap.pi_apply, LinearMap.proj_apply, Pi.zero_apply]
        rw [f2_apply, Fin.sum_univ_castSucc]
        simp [hJw2, h2])
      have h := congrFun h0 (finProdFinEquiv (i0.castSucc, Fin.last c))
      rw [f2_apply, Fin.sum_univ_castSucc] at h
      simpa [Fin.castSucc_inj, hJw1, h1, hJw3] using h
    funext t
    rcases t with j | k | ⟨⟩
    · exact h1 j
    · exact h2 k
    · exact h3
  have h5 : bilinearRank (f3.compl₂ J) ≤ bilinearRank f3 :=
    bilinearRank_comp_le f3 (f3.compl₂ J) LinearMap.id J LinearMap.id fun _ _ => rfl
  -- a linear form that vanishes on every slice of rank at most one
  have Jw1 : ∀ y j, J y (finProdFinEquiv (j.castSucc, Fin.last c)) = y (Sum.inl j) :=
    fun y j => J_apply y (Sum.inl j)
  have Jw2 : ∀ y k, J y (finProdFinEquiv (Fin.last b, k.castSucc)) = y (Sum.inr (Sum.inl k)) :=
    fun y k => J_apply y (Sum.inr (Sum.inl k))
  have Jw3 : ∀ y, J y (finProdFinEquiv (Fin.last b, Fin.last c)) = y (Sum.inr (Sum.inr ())) :=
    fun y => J_apply y (Sum.inr (Sum.inr ()))
  let i0 : Fin a := ⟨0, by omega⟩
  let i1 : Fin a := ⟨1, by omega⟩
  have h10 : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
  have hg : ∀ x y, (f3.compl₂ J) x y = π (f2 x (J y)) := fun x y => rfl
  let θ : (Fin b ⊕ Fin c ⊕ Unit → F) →ₗ[F] F :=
    (LinearMap.proj (finProdFinEquiv (i0.castSucc, Fin.last c))).comp
      ((f3 (ev F i0.castSucc (Fin.last b))).comp J)
  have hθ_apply : ∀ y, θ y = (f3.compl₂ J) (ev F i0.castSucc (Fin.last b)) y
      (finProdFinEquiv (i0.castSucc, Fin.last c)) := fun y => rfl
  have Φx : ∀ (y : Fin b ⊕ Fin c ⊕ Unit → F) (i : Fin a), (∀ k, y (Sum.inr (Sum.inl k)) = 0) →
      Φ (f2 (ev F i.castSucc (Fin.last b)) (J y)) = 0 := by
    intro y i hv
    funext ⟨i', k⟩
    simp only [Φ, LinearMap.pi_apply, LinearMap.proj_apply, Pi.zero_apply]
    rw [f2_apply, Fin.sum_univ_castSucc]
    simp [Jw2, hv]
  let y0 : Fin b ⊕ Fin c ⊕ Unit → F := Pi.single (Sum.inr (Sum.inr ())) 1
  have hy0 : θ y0 ≠ 0 := by
    rw [hθ_apply, hg, hπ _ (Φx y0 i0 (fun k => by simp [y0]))]
    rw [f2_apply, Fin.sum_univ_castSucc]
    simp [Jw1, Jw3, y0]
  have hθ : ∀ y (φ : (Fin ((a + 1) * (b + 1)) → F) →ₗ[F] F) (cc : Fin ((a + 1) * (c + 1)) → F),
      (∀ x, (f3.compl₂ J) x y = φ x • cc) → θ y = 0 := by
    intro y φ cc hy
    have red : ∀ x o, Φ (f2 x (J y)) = 0 → φ x * cc o = f2 x (J y) o := by
      intro x o h0
      have h1 := congrFun (hy x) o
      rw [hg, hπ _ h0] at h1
      rw [h1]
      rfl
    have Φα : Φ (f2 (ev F (Fin.last a) (Fin.last b)) (J y)) = 0 := by
      funext ⟨i, k⟩
      simp only [Φ, LinearMap.pi_apply, LinearMap.proj_apply, Pi.zero_apply]
      rw [f2_apply, Fin.sum_univ_castSucc]
      simp
    have F1 : ∀ k : Fin c, φ (ev F (Fin.last a) (Fin.last b)) *
        cc (finProdFinEquiv (Fin.last a, k.castSucc)) = y (Sum.inr (Sum.inl k)) := by
      intro k
      rw [red _ _ Φα, f2_apply, Fin.sum_univ_castSucc]
      simp [Jw2]
    have F2 : φ (ev F (Fin.last a) (Fin.last b)) *
        cc (finProdFinEquiv (Fin.last a, Fin.last c)) = 0 := by
      rw [red _ _ Φα, f2_apply, Fin.sum_univ_castSucc]
      simp
    have F3 : (∀ j, y (Sum.inl j) = 0) → φ (ev F (Fin.last a) (Fin.last b)) *
        cc (finProdFinEquiv (i0.castSucc, Fin.last c)) = 0 := by
      intro hw
      rw [red _ _ Φα, f2_apply, Fin.sum_univ_castSucc]
      simp [Jw1, hw]
    have F4 : ∀ j : Fin b, φ (ev F (Fin.last a) j.castSucc) *
        cc (finProdFinEquiv (Fin.last a, Fin.last c)) = y (Sum.inl j) := by
      intro j
      rw [red _ _ (by
        funext ⟨i, k⟩
        simp only [Φ, LinearMap.pi_apply, LinearMap.proj_apply, Pi.zero_apply]
        rw [f2_apply, Fin.sum_univ_castSucc]
        simp), f2_apply, Fin.sum_univ_castSucc]
      simp [Fin.castSucc_inj, Jw1]
    have F5 : ∀ i : Fin a, (∀ k, y (Sum.inr (Sum.inl k)) = 0) →
        φ (ev F i.castSucc (Fin.last b)) * cc (finProdFinEquiv (Fin.last a, Fin.last c)) = 0 := by
      intro i hv
      rw [red _ _ (Φx y i hv), f2_apply, Fin.sum_univ_castSucc]
      simp
    have F6 : ∀ i i' : Fin a, (∀ j, y (Sum.inl j) = 0) → (∀ k, y (Sum.inr (Sum.inl k)) = 0) →
        φ (ev F i.castSucc (Fin.last b)) * cc (finProdFinEquiv (i'.castSucc, Fin.last c)) =
          if i' = i then y (Sum.inr (Sum.inr ())) else 0 := by
      intro i i' hw hv
      rw [red _ _ (Φx y i hv), f2_apply, Fin.sum_univ_castSucc]
      by_cases hii : i' = i
      · subst hii
        simp [Jw1, Jw3, hw]
      · simp [Jw1, Jw3, hw, hii, Fin.castSucc_inj]
    have hθy : θ y = φ (ev F i0.castSucc (Fin.last b)) *
        cc (finProdFinEquiv (i0.castSucc, Fin.last c)) := by
      rw [hθ_apply, hy]
      rfl
    rw [hθy]
    by_cases hw : ∀ j, y (Sum.inl j) = 0
    · by_cases hv : ∀ k, y (Sum.inr (Sum.inl k)) = 0
      · have e00 := F6 i0 i0 hw hv
        have e01 := F6 i0 i1 hw hv
        have e11 := F6 i1 i1 hw hv
        have e10 := F6 i1 i0 hw hv
        rw [ite_eq_left rfl] at e00 e11
        rw [ite_eq_right h10] at e01
        rw [ite_eq_right h10.symm] at e10
        have hβ : y (Sum.inr (Sum.inr ())) * y (Sum.inr (Sum.inr ())) = 0 := by
          calc y (Sum.inr (Sum.inr ())) * y (Sum.inr (Sum.inr ()))
              = (φ (ev F i0.castSucc (Fin.last b)) * cc (finProdFinEquiv (i0.castSucc, Fin.last c))) *
                (φ (ev F i1.castSucc (Fin.last b)) * cc (finProdFinEquiv (i1.castSucc, Fin.last c))) := by
                rw [e00, e11]
            _ = (φ (ev F i0.castSucc (Fin.last b)) * cc (finProdFinEquiv (i1.castSucc, Fin.last c))) *
                (φ (ev F i1.castSucc (Fin.last b)) * cc (finProdFinEquiv (i0.castSucc, Fin.last c))) := by
                ring
            _ = 0 := by rw [e01, zero_mul]
        rw [e00]
        exact mul_self_eq_zero.mp hβ
      · push Not at hv
        obtain ⟨k, hk⟩ := hv
        have hα : φ (ev F (Fin.last a) (Fin.last b)) ≠ 0 := by
          intro h0
          apply hk
          rw [← F1 k, h0, zero_mul]
        rw [(mul_eq_zero.mp (F3 hw)).resolve_left hα, mul_zero]
    · push Not at hw
      obtain ⟨j, hj⟩ := hw
      have hc : cc (finProdFinEquiv (Fin.last a, Fin.last c)) ≠ 0 := by
        intro h0
        apply hj
        rw [← F4 j, h0, mul_zero]
      have hα : φ (ev F (Fin.last a) (Fin.last b)) = 0 := (mul_eq_zero.mp F2).resolve_right hc
      have hv : ∀ k, y (Sum.inr (Sum.inl k)) = 0 := fun k => by rw [← F1 k, hα, zero_mul]
      rw [(mul_eq_zero.mp (F5 i0 hv)).resolve_right hc, zero_mul]
  have h6 := succ_finrank_le_of_slices (f3.compl₂ J) hJ θ y0 hy0 hθ
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_unit, Fintype.card_prod] at h6 hp hq hr
  omega

end OneLayer

def termsPart0 : List (Term 25 30 30 ℤ) := [
  ⟨[(20, 1), (24, 1)], [(24, 1), (29, 1)], [(5, -1), (29, 1)]⟩,
  ⟨[(4, 1), (20, 1), (24, 1)], [(5, -1), (24, 1), (29, 1)], [(5, 1), (24, 1), (29, -1)]⟩,
  ⟨[(4, 1), (21, 1), (24, 1)], [(5, -1), (25, 1), (29, 1)], [(11, -1), (24, -1), (29, 1)]⟩,
  ⟨[(4, 1), (9, 1), (21, 1), (24, 1)], [(5, -1), (11, -1), (25, 1), (29, 1)], [(11, 1), (24, 1), (25, 1), (29, -1)]⟩,
  ⟨[(4, 1), (9, 1), (22, 1), (24, 1)], [(5, -1), (11, -1), (26, 1), (29, 1)], [(17, -1), (24, -1), (25, -1), (29, 1)]⟩,
  ⟨[(4, 1), (9, 1), (14, 1), (22, 1), (24, 1)], [(5, -1), (11, -1), (17, -1), (26, 1), (29, 1)], [(17, 1), (24, 1), (25, 1), (26, 1), (29, -1)]⟩,
  ⟨[(4, 1), (9, 1), (14, 1), (23, 1), (24, 1)], [(5, -1), (11, -1), (17, -1), (27, 1), (29, 1)], [(23, -1), (24, -1), (25, -1), (26, -1), (29, 1)]⟩,
  ⟨[(4, 1), (9, 1), (14, 1), (19, 1), (23, 1), (24, 1)], [(5, -1), (11, -1), (17, -1), (23, -1), (27, 1), (29, 1)], [(23, 1), (24, 1), (25, 1), (26, 1), (27, 1), (29, -1)]⟩,
  ⟨[(4, 1), (9, 1), (14, 1), (19, 1), (24, 1)], [(5, -1), (11, -1), (17, -1), (23, -1), (29, 1)], [(24, -1), (25, -1), (26, -1), (27, -1), (29, 1)]⟩,
  ⟨[(24, 1)], [(28, 1)], [(28, 1)]⟩,
  ⟨[(0, 1), (4, 1), (20, 1), (24, 1)], [(5, 1)], [(5, 1)]⟩,
  ⟨[(1, 1)], [(11, 1)], [(5, 1)]⟩,
  ⟨[(2, 1)], [(17, 1)], [(5, 1)]⟩,
  ⟨[(3, 1)], [(23, 1)], [(5, 1)]⟩,
  ⟨[(5, 1), (9, 1)], [(5, 1)], [(11, 1)]⟩,
  ⟨[(4, 1), (6, 1), (9, 1), (21, 1), (24, 1)], [(11, 1)], [(11, 1)]⟩,
  ⟨[(7, 1)], [(17, 1)], [(11, 1)]⟩,
  ⟨[(8, 1)], [(23, 1)], [(11, 1)]⟩,
  ⟨[(10, 1), (14, 1)], [(5, 1)], [(17, 1)]⟩,
  ⟨[(11, 1), (14, 1)], [(11, 1)], [(17, 1)]⟩,
  ⟨[(4, 1), (9, 1), (12, 1), (14, 1), (22, 1), (24, 1)], [(17, 1)], [(17, 1)]⟩,
  ⟨[(13, 1)], [(23, 1)], [(17, 1)]⟩,
  ⟨[(15, 1), (19, 1)], [(5, 1)], [(23, 1)]⟩,
  ⟨[(16, 1), (19, 1)], [(11, 1)], [(23, 1)]⟩,
  ⟨[(17, 1), (19, 1)], [(17, 1)], [(23, 1)]⟩,
  ⟨[(4, 1), (9, 1), (14, 1), (18, 1), (19, 1), (23, 1), (24, 1)], [(23, 1)], [(23, 1)]⟩,
  ⟨[(20, 1)], [(0, 1), (5, 1), (24, -1), (29, -1)], [(24, 1)]⟩,
  ⟨[(20, 1)], [(1, 1)], [(25, 1)]⟩,
  ⟨[(20, 1)], [(2, 1)], [(26, 1)]⟩,
  ⟨[(20, 1)], [(3, 1)], [(27, 1)]⟩,
  ⟨[(20, 1)], [(4, 1)], [(28, 1)]⟩,
  ⟨[(21, 1)], [(6, 1), (11, 1)], [(24, 1)]⟩,
  ⟨[(21, 1)], [(5, 1), (7, 1), (11, 1), (25, -1), (29, -1)], [(25, 1)]⟩,
  ⟨[(21, 1)], [(8, 1)], [(26, 1)]⟩,
  ⟨[(21, 1)], [(9, 1)], [(27, 1)]⟩,
  ⟨[(21, 1)], [(10, 1)], [(28, 1)]⟩,
  ⟨[(22, 1)], [(12, 1), (17, 1)], [(24, 1)]⟩,
  ⟨[(22, 1)], [(13, 1), (17, 1)], [(25, 1)]⟩,
  ⟨[(22, 1)], [(5, 1), (11, 1), (14, 1), (17, 1), (26, -1), (29, -1)], [(26, 1)]⟩,
  ⟨[(22, 1)], [(15, 1)], [(27, 1)]⟩
]

def termsPart1 : List (Term 25 30 30 ℤ) := [
  ⟨[(22, 1)], [(16, 1)], [(28, 1)]⟩,
  ⟨[(23, 1)], [(18, 1), (23, 1)], [(24, 1)]⟩,
  ⟨[(23, 1)], [(19, 1), (23, 1)], [(25, 1)]⟩,
  ⟨[(23, 1)], [(20, 1), (23, 1)], [(26, 1)]⟩,
  ⟨[(23, 1)], [(5, 1), (11, 1), (17, 1), (21, 1), (23, 1), (27, -1), (29, -1)], [(27, 1)]⟩,
  ⟨[(23, 1)], [(22, 1)], [(28, 1)]⟩,
  ⟨[(4, 1)], [(24, 1)], [(0, 1), (5, -1), (24, -1), (29, 1)]⟩,
  ⟨[(4, 1)], [(25, 1)], [(1, 1), (25, -1)]⟩,
  ⟨[(4, 1)], [(26, 1)], [(2, 1), (26, -1)]⟩,
  ⟨[(4, 1)], [(27, 1)], [(3, 1), (27, -1)]⟩,
  ⟨[(4, 1)], [(28, 1)], [(4, 1)]⟩,
  ⟨[(9, 1)], [(24, 1)], [(6, 1)]⟩,
  ⟨[(9, 1)], [(25, 1)], [(7, 1), (11, -1), (24, -1), (25, -1), (29, 1)]⟩,
  ⟨[(9, 1)], [(26, 1)], [(8, 1), (26, -1)]⟩,
  ⟨[(9, 1)], [(27, 1)], [(9, 1), (27, -1)]⟩,
  ⟨[(9, 1)], [(28, 1)], [(10, 1)]⟩,
  ⟨[(14, 1)], [(24, 1)], [(12, 1)]⟩,
  ⟨[(14, 1)], [(25, 1)], [(13, 1)]⟩,
  ⟨[(14, 1)], [(26, 1)], [(14, 1), (17, -1), (24, -1), (25, -1), (26, -1), (29, 1)]⟩,
  ⟨[(14, 1)], [(27, 1)], [(15, 1), (27, -1)]⟩,
  ⟨[(14, 1)], [(28, 1)], [(16, 1)]⟩,
  ⟨[(19, 1)], [(24, 1)], [(18, 1)]⟩,
  ⟨[(19, 1)], [(25, 1)], [(19, 1)]⟩,
  ⟨[(19, 1)], [(26, 1)], [(20, 1)]⟩,
  ⟨[(19, 1)], [(27, 1)], [(21, 1), (23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (29, 1)]⟩,
  ⟨[(19, 1)], [(28, 1)], [(22, 1)]⟩,
  ⟨[(24, 1)], [(29, 1)], [(29, -1)]⟩
]

def terms : List (Term 25 30 30 ℤ) :=
  termsPart0 ++ termsPart1

/-- `1` times the integer tensor, listed slice by slice. -/
def target : Fin 25 → Slice 30 30 ℤ :=
  StructuredMatMul.denseSlices fun i j o => 1 * (Tensor.oneLayerBoundary ℤ 4 4 5 0) i j o

theorem slice0 : checkSlice terms 0 (target 0) = true := by
  decide +kernel

theorem slice1 : checkSlice terms 1 (target 1) = true := by
  decide +kernel

theorem slice2 : checkSlice terms 2 (target 2) = true := by
  decide +kernel

theorem slice3 : checkSlice terms 3 (target 3) = true := by
  decide +kernel

theorem slice4 : checkSlice terms 4 (target 4) = true := by
  decide +kernel

theorem slice5 : checkSlice terms 5 (target 5) = true := by
  decide +kernel

theorem slice6 : checkSlice terms 6 (target 6) = true := by
  decide +kernel

theorem slice7 : checkSlice terms 7 (target 7) = true := by
  decide +kernel

theorem slice8 : checkSlice terms 8 (target 8) = true := by
  decide +kernel

theorem slice9 : checkSlice terms 9 (target 9) = true := by
  decide +kernel

theorem slice10 : checkSlice terms 10 (target 10) = true := by
  decide +kernel

theorem slice11 : checkSlice terms 11 (target 11) = true := by
  decide +kernel

theorem slice12 : checkSlice terms 12 (target 12) = true := by
  decide +kernel

theorem slice13 : checkSlice terms 13 (target 13) = true := by
  decide +kernel

theorem slice14 : checkSlice terms 14 (target 14) = true := by
  decide +kernel

theorem slice15 : checkSlice terms 15 (target 15) = true := by
  decide +kernel

theorem slice16 : checkSlice terms 16 (target 16) = true := by
  decide +kernel

theorem slice17 : checkSlice terms 17 (target 17) = true := by
  decide +kernel

theorem slice18 : checkSlice terms 18 (target 18) = true := by
  decide +kernel

theorem slice19 : checkSlice terms 19 (target 19) = true := by
  decide +kernel

theorem slice20 : checkSlice terms 20 (target 20) = true := by
  decide +kernel

theorem slice21 : checkSlice terms 21 (target 21) = true := by
  decide +kernel

theorem slice22 : checkSlice terms 22 (target 22) = true := by
  decide +kernel

theorem slice23 : checkSlice terms 23 (target 23) = true := by
  decide +kernel

theorem slice24 : checkSlice terms 24 (target 24) = true := by
  decide +kernel

theorem checked : check terms target = true := by
  rw [check_eq_true_iff]
  intro i
  fin_cases i
  · exact slice0
  · exact slice1
  · exact slice2
  · exact slice3
  · exact slice4
  · exact slice5
  · exact slice6
  · exact slice7
  · exact slice8
  · exact slice9
  · exact slice10
  · exact slice11
  · exact slice12
  · exact slice13
  · exact slice14
  · exact slice15
  · exact slice16
  · exact slice17
  · exact slice18
  · exact slice19
  · exact slice20
  · exact slice21
  · exact slice22
  · exact slice23
  · exact slice24

theorem length_terms : terms.length = 67 := by
  decide +kernel

theorem upper (R : Type) [Field R] :
    OpenTanuki.bilinearRank (Catalogue.matrixMultiplicationOneLayerBoundary R 4 4 5 (0 : R)) ≤ 67 := by
  have h := StructuredMatMul.tensorRank_le_of_check (Tensor.oneLayerBoundary ℤ 4 4 5 0) 1 terms checked R (by simp)
  have e : (fun i j o => (((Tensor.oneLayerBoundary ℤ 4 4 5 0) i j o : ℤ) : R)) = Tensor.oneLayerBoundary R 4 4 5 (0 : R) := by
    funext x y z
    exact (Tensor.oneLayerBoundary_eq_cast R 4 4 5 (by simp) x y z).symm
  rw [e, length_terms] at h
  rw [Catalogue.matrixMultiplicationOneLayerBoundary, Phase1.bilinearRank_tensorBilin]
  exact h

theorem main (R : Type) [Field R] :
    OpenTanuki.bilinearRank (Catalogue.matrixMultiplicationOneLayerBoundary R 4 4 5 (0 : R)) = 67 := by
  refine le_antisymm (upper R) ((le_of_eq (by norm_num)).trans (lower0 4 4 5 (by norm_num)))

end MatrixAlgebras.R000609