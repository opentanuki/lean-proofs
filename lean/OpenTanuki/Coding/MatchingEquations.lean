import OpenTanuki.Coding.ListDecoding
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Coprime.Lemmas

/-! The rank of the matching equations of a generic Reed-Solomon code. The argument follows the
use of Corollary 1.15, Theorem 1.16 and Proposition 4.4 of J. Brakensiek, S. Gopi and V. Makam,
arXiv:2206.05256v4, but it needs only the dual form of the intersection formula for generic
Reed-Solomon codes (`finrank_iSup_setVec_eq_min`, the dual form of Lemma 3.1 of the paper for
these codes) and the duality of Reed-Solomon codes.

Let `a_b` (`b ∈ σ`) be points of a field `K`, let `p` be a natural number, and let `E c`
(`c ∈ κ`, `|κ| = g`) be finite sets of indices. Write `S = ∑ c, |E c|`, `U = ⋃ c, E c`,
`R = |U|` and `O = S - R`. The matching equations ask that families `r c` of polynomials of
degree less than `p` satisfy `r c (a_b) = r c' (a_b)` whenever `b ∈ E c ∩ E c'`. There are `O`
independent such conditions at most, one fewer than the number of sets containing `b`, for each
`b ∈ U`. Equivalently, the matching space of pairs `(y, r)`, with a word `y` vanishing outside
`U` and `r c (a_b) = y_b` for `b ∈ E c`, has dimension `R + g p - S` or more, since it is the
kernel of a map to a space of dimension `S + |σ| - R`.

At generic points the bound is attained when every subfamily of at least two sets, each of size
at least `p`, satisfies the overlap bound `∑ c ∈ P, |E c| + 1 ≤ |⋃ c ∈ P, E c| + (|P| - 1) p`.
Distinct polynomials with agreement sets `E c` satisfy it, by the list-decoding theorem. The
proof projects the matching space to the word `y`, as follows.
- Over the zero word, each `r c` vanishes on `E c`, so the fibre has dimension at most
  `∑ c, (p - |E c|)`.
- Every word in the image agrees on `E c` with a codeword, for each `c` with `|E c| ≥ p`. So its
  syndrome lies in the intersection `W` of the syndrome images of the vectors supported on
  `U \ E c`. The kernel of the syndrome map on words supported on `U` has dimension at most
  `R - (R - p)`.
- The sum of the spaces `V_{R-p}(U \ E c)` annihilates `W`. By the intersection formula and the
  overlap bound, its dimension is at least `∑ c, (|E c| - p)` over the sets with `|E c| ≥ p`, the
  minimum being attained at the partition into singletons.
Adding the three bounds gives dimension at most `R + g p - S`. Hence the matching equations have
rank exactly `O`. -/

open Polynomial Module

namespace OpenTanuki.Coding

section Helpers

variable {K : Type*} [Field K] {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem rootPoly_setVec {R : Type*} [CommRing R] (a : σ → R) (E : Finset σ) :
    rootPoly a (setVec E) = ∏ b ∈ E, (X - C (a b)) := by
  rw [rootPoly, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ E)]
  have h1 : ∏ x ∈ Finset.univ.filter (· ∈ E), (X - C (a x)) ^ setVec E x =
      ∏ b ∈ E, (X - C (a b)) := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact Finset.prod_congr rfl fun b hb => by simp [setVec, hb]
  have h2 : ∏ x ∈ Finset.univ.filter (fun x => ¬ x ∈ E), (X - C (a x)) ^ setVec E x = 1 :=
    Finset.prod_eq_one fun b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      simp [setVec, hb]
  rw [h1, h2, mul_one]

/-- For points `a_b` distinct on `E`, the space `V_k(E)` consists exactly of the polynomials of
degree less than `k` that vanish at every `a_b` with `b ∈ E`. -/
theorem mem_rootSpace_setVec_iff (a : σ → K) {E : Finset σ} (hinj : Set.InjOn a E) (k : ℕ)
    (f : K[X]) :
    f ∈ rootSpace a k (setVec E) ↔ f ∈ degreeLT K k ∧ ∀ b ∈ E, f.eval (a b) = 0 := by
  constructor
  · intro hf
    refine ⟨rootSpace_le_degreeLT a k _ hf, fun b hb => ?_⟩
    have : 1 ≤ setVec E b := by simp [setVec, hb]
    exact eval_eq_zero_of_mem_rootSpace a this hf
  · rintro ⟨hfk, hf0⟩
    have hdvd : rootPoly a (setVec E) ∣ f := by
      rw [rootPoly_setVec]
      refine Finset.prod_dvd_of_coprime ?_ fun b hb => dvd_iff_isRoot.mpr (hf0 b hb)
      intro i hi j hj hij
      exact isCoprime_X_sub_C_of_isUnit_sub
        (Ne.isUnit (sub_ne_zero.mpr fun h => hij (hinj hi hj h)))
    obtain ⟨g, rfl⟩ := hdvd
    refine ⟨g, ?_, rfl⟩
    by_cases hg : g = 0
    · simp [hg]
    have hne := rootPoly_ne_zero a (setVec E)
    rw [mem_degreeLT, degree_eq_natDegree (mul_ne_zero hne hg), Nat.cast_lt,
      natDegree_mul hne hg, natDegree_rootPoly, wt_setVec] at hfk
    show g ∈ degreeLT K (k - wt (setVec E))
    rw [mem_degreeLT, degree_eq_natDegree hg, Nat.cast_lt, wt_setVec]
    omega

theorem finrank_suppSpace_le (J : Finset σ) : finrank K (suppSpace K J) ≤ J.card := by
  let f : suppSpace K J →ₗ[K] (J → K) :=
    { toFun := fun y b => (y : σ → K) b
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    intro y y' h
    ext b
    by_cases hb : b ∈ J
    · exact congrFun h ⟨b, hb⟩
    · rw [y.2 b hb, y'.2 b hb]
  have := LinearMap.finrank_le_finrank_of_injective hf
  simpa using this

end Helpers

section RankNullity

variable {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup V'] [Module K V']

/-- Rank-nullity on a subspace: `dim A = dim (A ∩ ker g) + dim g(A)`. -/
theorem finrank_inf_ker_add_finrank_map (g : V →ₗ[K] V') (A : Submodule K V) :
    finrank K ↥(A ⊓ LinearMap.ker g) + finrank K ↥(A.map g) = finrank K A := by
  have h := LinearMap.finrank_range_add_finrank_ker (g ∘ₗ A.subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype] at h
  have hker : finrank K ↥(LinearMap.ker (g ∘ₗ A.subtype)) = finrank K ↥(A ⊓ LinearMap.ker g) := by
    have e : LinearMap.ker (g ∘ₗ A.subtype) = (A ⊓ LinearMap.ker g).comap A.subtype := by
      rw [LinearMap.ker_comp, Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq]
    rw [e]
    exact (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq
  omega

end RankNullity

section Matching

variable {K : Type*} [Field K] {σ : Type*} [Fintype σ] [DecidableEq σ]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The matching space of row sets `E c` (`c ∈ κ`) at points `a_b`: the pairs `(y, r)` of a word
`y` vanishing outside `⋃ c, E c` and polynomials `r c` of degree less than `p` with
`r c (a_b) = y_b` for every `b ∈ E c`. -/
def matchSpace (a : σ → K) (p : ℕ) (E : κ → Finset σ) :
    Submodule K ((σ → K) × (κ → degreeLT K p)) where
  carrier := {x | (∀ b ∉ Finset.univ.biUnion E, x.1 b = 0) ∧
    ∀ c, ∀ b ∈ E c, (x.2 c : K[X]).eval (a b) = x.1 b}
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨fun b hb => by simp [hx1 b hb, hy1 b hb], fun c b hb => ?_⟩
    simp [hx2 c b hb, hy2 c b hb]
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ => by simp⟩
  smul_mem' := by
    rintro t x ⟨hx1, hx2⟩
    refine ⟨fun b hb => by simp [hx1 b hb], fun c b hb => ?_⟩
    simp [hx2 c b hb]

/-- The solutions of the matching equations: the families `r c` of polynomials
of degree less than `p` such that `r c (a_b) = r c' (a_b)` whenever `b ∈ E c ∩ E c'`. -/
def matchSol (a : σ → K) (p : ℕ) (E : κ → Finset σ) : Submodule K (κ → degreeLT K p) where
  carrier := {r | ∀ b, ∀ c c', b ∈ E c → b ∈ E c' →
    (r c : K[X]).eval (a b) = (r c' : K[X]).eval (a b)}
  add_mem' := by
    intro r r' hr hr' b c c' hc hc'
    simp [hr b c c' hc hc', hr' b c c' hc hc']
  zero_mem' := fun _ _ _ _ _ => by simp
  smul_mem' := by
    intro t r hr b c c' hc hc'
    simp [hr b c c' hc hc']

omit [Fintype σ] [DecidableEq κ] in
/-- The matching equations and the matching space have the same dimension: the polynomials
determine the word on `⋃ c, E c`. -/
theorem finrank_matchSol (a : σ → K) (p : ℕ) (E : κ → Finset σ) :
    finrank K (matchSol a p E) = finrank K (matchSpace a p E) := by
  classical
  have hmap : (matchSpace a p E).map (LinearMap.snd K (σ → K) (κ → degreeLT K p)) =
      matchSol a p E := by
    apply le_antisymm
    · rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩ b c c' hc hc'
      simp only [LinearMap.snd_apply]
      rw [hx2 c b hc, hx2 c' b hc']
    · intro r hr
      let y : σ → K := fun b => if h : ∃ c, b ∈ E c then (r h.choose : K[X]).eval (a b) else 0
      refine ⟨(y, r), ⟨fun b hb => ?_, fun c b hb => ?_⟩, rfl⟩
      · have : ¬ ∃ c, b ∈ E c := fun ⟨c, hc⟩ =>
          hb (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, hc⟩)
        simp [y, this]
      · have h : ∃ c, b ∈ E c := ⟨c, hb⟩
        simp only [y, h, ↓reduceDIte]
        exact hr b c h.choose hb h.choose_spec
  rw [← hmap, finrank_map_of_injOn]
  rintro x ⟨hx1, hx2⟩ h0
  simp only [LinearMap.snd_apply] at h0
  refine Prod.ext ?_ h0
  funext b
  by_cases hb : b ∈ Finset.univ.biUnion E
  · obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.mp hb
    rw [← hx2 c b hc, h0]
    simp
  · exact hx1 b hb

omit [DecidableEq κ] in
/-- The lower bound for the matching space, valid at any points: it is the kernel of a linear
map to a space of dimension `∑ c, |E c| + |σ| - |⋃ c, E c|`. -/
theorem le_finrank_matchSpace (a : σ → K) (p : ℕ) (E : κ → Finset σ) :
    (Finset.univ.biUnion E).card + Fintype.card κ * p ≤
      finrank K (matchSpace a p E) + ∑ c, (E c).card := by
  classical
  set U := Finset.univ.biUnion E
  let Θ : ((σ → K) × (κ → degreeLT K p)) →ₗ[K] (((Σ c, ↥(E c)) → K) × ({b // b ∉ U} → K)) :=
    { toFun := fun x => (fun cb => (x.2 cb.1 : K[X]).eval (a cb.2) - x.1 cb.2,
        fun b => x.1 b.1)
      map_add' := fun x y => by
        ext cb <;> simp [sub_add_sub_comm]
      map_smul' := fun t x => by
        ext cb <;> simp [mul_sub] }
  have hker : LinearMap.ker Θ = matchSpace a p E := by
    ext x
    simp only [LinearMap.mem_ker, Prod.ext_iff, funext_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun b hb => h2 ⟨b, hb⟩, fun c b hb => sub_eq_zero.mp (h1 ⟨c, ⟨b, hb⟩⟩)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun cb => sub_eq_zero.mpr (h2 cb.1 cb.2 cb.2.2), fun b => h1 b.1 b.2⟩
  have h := LinearMap.finrank_range_add_finrank_ker Θ
  rw [hker] at h
  have hrange := Submodule.finrank_le (LinearMap.range Θ)
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Fintype.card_sigma] at hrange
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_pi_fintype] at h
  simp only [finrank_degreeLT, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Fintype.card_coe] at h hrange
  have hc : Fintype.card {b // b ∉ U} = Fintype.card σ - U.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have hU : U.card ≤ Fintype.card σ := Finset.card_le_univ U
  omega

end Matching

section RankO

variable {F : Type*} [Field F] {σ : Type*} [Fintype σ] [DecidableEq σ]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The upper bound for the matching space at points `a_b` satisfying the lower bound of the
intersection formula in degree `|U| - p`, where `U = ⋃ c, E c`, under the overlap bound for every
subfamily of at least two sets of size at least `p`. -/
theorem finrank_matchSpace_le_of {K : Type*} [Field K] (a : σ → K) (p : ℕ) (E : κ → Finset σ)
    (U : Finset σ) (hEU : ∀ c, E c ⊆ U) (hUE : ∀ b ∈ U, ∃ c, b ∈ E c) (hinj : Set.InjOn a U)
    (hT2 : ∀ (S : Finset κ) (A : κ → Finset σ) (D : ℕ), (∀ c ∈ S, (A c).card ≤ U.card - p) →
      (∀ Ps, IsPartition S Ps → D ≤ ∑ P ∈ Ps, (U.card - p - (inter A P).card)) →
      D ≤ finrank K ↥(⨆ c ∈ S, rootSpace a (U.card - p) (setVec (A c))))
    (hover : ∀ P : Finset κ, 2 ≤ P.card → (∀ c ∈ P, p ≤ (E c).card) →
      ∑ c ∈ P, (E c).card + 1 ≤ (P.biUnion E).card + (P.card - 1) * p) :
    finrank K (matchSpace a p E) + ∑ c, (E c).card ≤ U.card + Fintype.card κ * p := by
  classical
  have hUeq : Finset.univ.biUnion E = U := by
    ext b
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨c, hc⟩ => hEU c hc, hUE b⟩
  have hDcard : ∀ c, (U \ E c).card = U.card - (E c).card := fun c =>
    Finset.card_sdiff_of_subset (hEU c)
  have hEcard : ∀ c, (E c).card ≤ U.card := fun c => Finset.card_le_card (hEU c)
  have hDm : ∀ c ∈ Finset.univ.filter (fun c => p ≤ (E c).card),
      (U \ E c).card ≤ U.card - p := fun c hc => by
    have := (Finset.mem_filter.mp hc).2
    rw [hDcard]; omega
  -- rank-nullity for the projection to the word
  have hsplit := finrank_inf_ker_add_finrank_map (LinearMap.fst K (σ → K) (κ → degreeLT K p))
    (matchSpace a p E)
  -- (a) the fibre over the zero word
  have hker : finrank K ↥(matchSpace a p E ⊓
      LinearMap.ker (LinearMap.fst K (σ → K) (κ → degreeLT K p))) ≤ ∑ c, (p - (E c).card) := by
    have hmem : ∀ x : ↥(matchSpace a p E ⊓
        LinearMap.ker (LinearMap.fst K (σ → K) (κ → degreeLT K p))),
        ∀ c, ((x : (σ → K) × (κ → degreeLT K p)).2 c : K[X]) ∈ rootSpace a p (setVec (E c)) := by
      intro x c
      obtain ⟨⟨_, hx2⟩, hx0⟩ := x.2
      rw [mem_rootSpace_setVec_iff a (hinj.mono (Finset.coe_subset.mpr (hEU c)))]
      refine ⟨((x : (σ → K) × (κ → degreeLT K p)).2 c).2, fun b hb => ?_⟩
      rw [hx2 c b hb]
      have : (x : (σ → K) × (κ → degreeLT K p)).1 = 0 := hx0
      rw [this]; rfl
    let Ψ : ↥(matchSpace a p E ⊓ LinearMap.ker (LinearMap.fst K (σ → K) (κ → degreeLT K p)))
        →ₗ[K] ((c : κ) → ↥(rootSpace a p (setVec (E c)))) :=
      { toFun := fun x c => ⟨_, hmem x c⟩
        map_add' := fun x y => by ext c; rfl
        map_smul' := fun t x => by ext c; rfl }
    have hΨ : Function.Injective Ψ := by
      intro x y h
      have h2 : (x : (σ → K) × (κ → degreeLT K p)).2 = (y : (σ → K) × (κ → degreeLT K p)).2 := by
        funext c
        have := congrArg Subtype.val (congrFun h c)
        exact Subtype.ext this
      have h1 : (x : (σ → K) × (κ → degreeLT K p)).1 = (y : (σ → K) × (κ → degreeLT K p)).1 := by
        have hx : (x : (σ → K) × (κ → degreeLT K p)).1 = 0 := x.2.2
        have hy : (y : (σ → K) × (κ → degreeLT K p)).1 = 0 := y.2.2
        rw [hx, hy]
      exact Subtype.ext (Prod.ext h1 h2)
    have h := LinearMap.finrank_le_finrank_of_injective hΨ
    rw [Module.finrank_pi_fintype] at h
    refine h.trans (le_of_eq (Finset.sum_congr rfl fun c _ => ?_))
    rw [finrank_rootSpace, wt_setVec]
  -- (b) the words lie in the preimage under the syndrome map of an intersection
  have himage : (matchSpace a p E).map (LinearMap.fst K (σ → K) (κ → degreeLT K p)) ≤
      suppSpace K U ⊓ (⨅ c ∈ Finset.univ.filter (fun c => p ≤ (E c).card),
        (suppSpace K (U \ E c)).map (syndrome U a (U.card - p))).comap
          (syndrome U a (U.card - p)) := by
    rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
    refine ⟨fun b hb => hx1 b (hUeq ▸ hb), ?_⟩
    simp only [LinearMap.fst_apply]
    refine (Submodule.mem_iInf _).mpr fun c => (Submodule.mem_iInf _).mpr fun _ => ?_
    refine ⟨fun b => if b ∈ U \ E c then x.1 b - (x.2 c : K[X]).eval (a b) else 0,
      fun b hb => by simp [hb], ?_⟩
    ext h
    rw [syndrome_apply, syndrome_apply, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    have h0 := sum_nodalWeight_mul_eval_mul_eq_zero U a hinj (x.2 c).2 h.2
    have key : ∑ b ∈ U, (Lagrange.nodalWeight U a b *
        (if b ∈ U \ E c then x.1 b - (x.2 c : K[X]).eval (a b) else 0) * (h : K[X]).eval (a b) -
        Lagrange.nodalWeight U a b * x.1 b * (h : K[X]).eval (a b)) =
        -∑ b ∈ U, Lagrange.nodalWeight U a b * (x.2 c : K[X]).eval (a b) *
          (h : K[X]).eval (a b) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b hb => ?_
      by_cases hbD : b ∈ U \ E c
      · simp only [hbD, ↓reduceIte]; ring
      · have hbE : b ∈ E c := by
          by_contra h'
          exact hbD (Finset.mem_sdiff.mpr ⟨hb, h'⟩)
        simp only [hbD, ↓reduceIte, ← hx2 c b hbE]; ring
    rw [key, h0, neg_zero]
  have hY := finrank_inf_ker_add_finrank_map (syndrome U a (U.card - p))
    (suppSpace K U ⊓ (⨅ c ∈ Finset.univ.filter (fun c => p ≤ (E c).card),
        (suppSpace K (U \ E c)).map (syndrome U a (U.card - p))).comap
          (syndrome U a (U.card - p)))
  have hY1 : finrank K ↥((suppSpace K U ⊓ (⨅ c ∈ Finset.univ.filter (fun c => p ≤ (E c).card),
        (suppSpace K (U \ E c)).map (syndrome U a (U.card - p))).comap
          (syndrome U a (U.card - p))) ⊓ LinearMap.ker (syndrome U a (U.card - p))) ≤
      finrank K ↥(suppSpace K U ⊓ LinearMap.ker (syndrome U a (U.card - p))) :=
    Submodule.finrank_mono (inf_le_inf_right _ inf_le_left)
  have hY2 : finrank K ↥((suppSpace K U ⊓ (⨅ c ∈ Finset.univ.filter (fun c => p ≤ (E c).card),
        (suppSpace K (U \ E c)).map (syndrome U a (U.card - p))).comap
          (syndrome U a (U.card - p))).map (syndrome U a (U.card - p))) ≤
      finrank K ↥(⨅ c ∈ Finset.univ.filter (fun c => p ≤ (E c).card),
        (suppSpace K (U \ E c)).map (syndrome U a (U.card - p))) :=
    Submodule.finrank_mono (Submodule.map_le_iff_le_comap.mpr inf_le_right)
  -- (c) the kernel of the syndrome map on words supported on `U`
  have hS := finrank_inf_ker_add_finrank_map (syndrome U a (U.card - p)) (suppSpace K U)
  have hSU := finrank_suppSpace_le (K := K) U
  have hSm : U.card - p ≤ finrank K ↥((suppSpace K U).map (syndrome U a (U.card - p))) := by
    obtain ⟨J0, hJ0U, hJ0⟩ := Finset.exists_subset_card_eq (show U.card - p ≤ U.card by omega)
    have h1 : finrank K ↥((suppSpace K J0).map (syndrome U a (U.card - p))) =
        finrank K (suppSpace K J0) :=
      finrank_map_of_injOn _ _ fun y hy h0 =>
        eq_zero_of_syndrome_eq_zero U a hinj hJ0U hJ0.le hy h0
    have h2 := le_finrank_suppSpace (K := K) J0
    have h3 : finrank K ↥((suppSpace K J0).map (syndrome U a (U.card - p))) ≤
        finrank K ↥((suppSpace K U).map (syndrome U a (U.card - p))) :=
      Submodule.finrank_mono (Submodule.map_mono (suppSpace_mono hJ0U))
    omega
  -- (d) the annihilator bound
  have hWup : finrank K ↥(⨅ c ∈ Finset.univ.filter (fun c => p ≤ (E c).card),
        (suppSpace K (U \ E c)).map (syndrome U a (U.card - p))) +
      finrank K ↥(⨆ c ∈ Finset.univ.filter (fun c => p ≤ (E c).card),
        rootSpace a (U.card - p) (setVec (U \ E c))) ≤ U.card - p := by
    have hle : (⨆ c ∈ Finset.univ.filter (fun c => p ≤ (E c).card),
          rootSpace a (U.card - p) (setVec (U \ E c))) ≤
        ((⨅ c ∈ Finset.univ.filter (fun c => p ≤ (E c).card),
          (suppSpace K (U \ E c)).map (syndrome U a (U.card - p))).dualCoannihilator).map
            (degreeLT K (U.card - p)).subtype := by
      refine iSup₂_le fun c hc f hf => ?_
      have hfm : f ∈ degreeLT K (U.card - p) := rootSpace_le_degreeLT a _ _ hf
      refine ⟨⟨f, hfm⟩, (Submodule.mem_dualCoannihilator _).mpr fun φ hφ => ?_, rfl⟩
      have hφc : φ ∈ (suppSpace K (U \ E c)).map (syndrome U a (U.card - p)) :=
        (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hφ c) hc
      obtain ⟨y, hy, rfl⟩ := hφc
      rw [syndrome_apply]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : b ∈ U \ E c
      · have h1 : 1 ≤ setVec (U \ E c) b := by simp [setVec, hb]
        rw [eval_eq_zero_of_mem_rootSpace a h1 hf, mul_zero]
      · rw [hy b hb, mul_zero, zero_mul]
    have hFD2 : FiniteDimensional K ↥(((⨅ c ∈ Finset.univ.filter (fun c => p ≤ (E c).card),
          (suppSpace K (U \ E c)).map (syndrome U a (U.card - p))).dualCoannihilator).map
            (degreeLT K (U.card - p)).subtype) :=
      Submodule.finiteDimensional_of_le (Submodule.map_subtype_le _ _)
    have h1 := Submodule.finrank_mono hle
    have h2 := (Submodule.equivMapOfInjective _ (Submodule.injective_subtype
      (degreeLT K (U.card - p))) ((⨅ c ∈ Finset.univ.filter (fun c => p ≤ (E c).card),
          (suppSpace K (U \ E c)).map (syndrome U a (U.card - p))).dualCoannihilator)).finrank_eq
    have h3 := Subspace.finrank_add_finrank_dualCoannihilator_eq
      (⨅ c ∈ Finset.univ.filter (fun c => p ≤ (E c).card),
          (suppSpace K (U \ E c)).map (syndrome U a (U.card - p)))
    rw [finrank_degreeLT] at h3
    omega
  -- (e) the intersection formula with the overlap bound
  have hT : ∑ c ∈ Finset.univ.filter (fun c => p ≤ (E c).card), ((E c).card - p) ≤
      finrank K ↥(⨆ c ∈ Finset.univ.filter (fun c => p ≤ (E c).card),
        rootSpace a (U.card - p) (setVec (U \ E c))) := by
    refine hT2 _ (fun c => U \ E c) _ hDm fun Ps hPs => ?_
    rw [hPs.sum_eq]
    refine Finset.sum_le_sum fun P hP => ?_
    have hPne := hPs.nonempty P hP
    have hPJ := hPs.subset hP
    have hPp : ∀ c ∈ P, p ≤ (E c).card := fun c hc => (Finset.mem_filter.mp (hPJ hc)).2
    have hinter : inter (fun c => U \ E c) P = U \ P.biUnion E := by
      ext b
      rw [mem_inter hPne, Finset.mem_sdiff, Finset.mem_biUnion]
      constructor
      · intro h
        obtain ⟨c, hc⟩ := hPne
        exact ⟨(Finset.mem_sdiff.mp (h c hc)).1,
          fun ⟨c', hc', hb⟩ => (Finset.mem_sdiff.mp (h c' hc')).2 hb⟩
      · rintro ⟨hbU, hb⟩ c hc
        exact Finset.mem_sdiff.mpr ⟨hbU, fun h => hb ⟨c, hc, h⟩⟩
    have hPU : P.biUnion E ⊆ U := Finset.biUnion_subset.mpr fun c _ => hEU c
    rw [hinter, Finset.card_sdiff_of_subset hPU]
    have hU1 : ∀ c ∈ P, (E c).card ≤ (P.biUnion E).card := fun c hc =>
      Finset.card_le_card (Finset.subset_biUnion_of_mem E hc)
    have hsumP : ∑ c ∈ P, ((E c).card - p) + P.card * p = ∑ c ∈ P, (E c).card := by
      rw [← Finset.sum_const_nat (fun (_ : κ) _ => rfl), ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c hc => Nat.sub_add_cancel (hPp c hc)
    have hUc := Finset.card_le_card hPU
    by_cases h1 : P.card = 1
    · obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp h1
      have := hEcard c
      have := hPp c (Finset.mem_singleton_self c)
      simp only [Finset.sum_singleton, Finset.singleton_biUnion]
      omega
    · have h2 : 2 ≤ P.card := by have := Finset.card_pos.mpr hPne; omega
      have h := hover P h2 hPp
      obtain ⟨c0, hc0⟩ := hPne
      have := hU1 c0 hc0
      have := hPp c0 hc0
      have e : (P.card - 1) * p + p = P.card * p := by
        conv_rhs => rw [show P.card = P.card - 1 + 1 by omega]
        ring
      omega
  -- (f) assembling the bounds
  have hsum1 : ∑ c, (p - (E c).card) + ∑ c, (E c).card =
      ∑ c, ((E c).card - p) + Fintype.card κ * p := by
    calc ∑ c, (p - (E c).card) + ∑ c, (E c).card = ∑ c, (p - (E c).card + (E c).card) :=
          Finset.sum_add_distrib.symm
      _ = ∑ c, (((E c).card - p) + p) := Finset.sum_congr rfl fun c _ => by omega
      _ = ∑ c, ((E c).card - p) + ∑ _c : κ, p := Finset.sum_add_distrib
      _ = _ := by rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ]
  have hsum2 : ∑ c, ((E c).card - p) =
      ∑ c ∈ Finset.univ.filter (fun c => p ≤ (E c).card), ((E c).card - p) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun c _ => by split_ifs with h <;> omega
  have hmono := Submodule.finrank_mono himage
  omega

end RankO

section RankO

variable {F : Type*} [Field F] {σ : Type*} [Fintype σ] [DecidableEq σ]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The rank of the matching equations at generic points. Let `a_b` (`b ∈ σ`) be the variables of
`K = F(a_b : b ∈ σ)`, let `p` be a natural number, and let `E c` (`c ∈ κ`, `|κ| = g`) be finite
sets of indices. Write `S = ∑ c, |E c|`, `R = |⋃ c, E c|` and `O = S - R`. Suppose that every
subfamily `P` of at least two sets, each of size at least `p`, satisfies the overlap bound
`∑ c ∈ P, |E c| + 1 ≤ |⋃ c ∈ P, E c| + (|P| - 1) p`. Then the families `r c` of polynomials of
degree less than `p` with `r c (a_b) = r c' (a_b)` whenever `b ∈ E c ∩ E c'` form a space of
dimension `g p - O`: the matching equations have rank `O` on the `g` polynomials. -/
theorem genericRS_finrank_matchSol (p : ℕ) (E : κ → Finset σ)
    (hover : ∀ P : Finset κ, 2 ≤ P.card → (∀ c ∈ P, p ≤ (E c).card) →
      ∑ c ∈ P, (E c).card + 1 ≤ (P.biUnion E).card + (P.card - 1) * p) :
    finrank (FractionRing (MvPolynomial σ F)) (matchSol (genericPoint F σ) p E) +
      ∑ c, (E c).card = (Finset.univ.biUnion E).card + Fintype.card κ * p := by
  rw [finrank_matchSol]
  refine le_antisymm ?_ (le_finrank_matchSpace _ p E)
  exact finrank_matchSpace_le_of (genericPoint F σ) p E (Finset.univ.biUnion E)
    (fun c => Finset.subset_biUnion_of_mem E (Finset.mem_univ c))
    (fun b hb => by
      obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.mp hb
      exact ⟨c, hc⟩)
    (genericPoint_injective F).injOn
    (fun S A D hA hD => le_finrank_iSup_setVec (F := F) _ A S hA D hD) hover

/-- The rank of the matching equations for distinct polynomials, at generic points.
Let `a_b` (`b ∈ σ`) be the variables of `K = F(a_b : b ∈ σ)`, and let `r c` (`c ∈ κ`, `|κ| = g`)
be pairwise distinct polynomials of degree less than `p` over `K`. Let `l` be a
word, and let `E c` be sets of indices `b` with `r c (a_b) = l_b`. Write `S = ∑ c, |E c|`,
`R = |⋃ c, E c|` and `O = S - R`. Then the matching equations
`r' c (a_b) = r' c' (a_b)` for `b ∈ E c ∩ E c'`, in families `r'` of polynomials of degree less
than `p`, have a solution space of dimension `g p - O`, that is, they have rank `O`. -/
theorem genericRS_rank_matching (p : ℕ) (r : κ → (FractionRing (MvPolynomial σ F))[X])
    (hr : ∀ c, r c ∈ degreeLT _ p) (hinj : Function.Injective r)
    (l : σ → FractionRing (MvPolynomial σ F)) (E : κ → Finset σ)
    (hE : ∀ c, ∀ b ∈ E c, (r c).eval (genericPoint F σ b) = l b) :
    finrank (FractionRing (MvPolynomial σ F)) (matchSol (genericPoint F σ) p E) +
      ∑ c, (E c).card = (Finset.univ.biUnion E).card + Fintype.card κ * p := by
  refine genericRS_finrank_matchSol p E fun P hP2 _ => ?_
  have h := genericRS_overlap (F := F) p (κ := P) (by rwa [Fintype.card_coe])
    (fun c => r c) (fun c => hr c) (hinj.comp Subtype.val_injective) l (fun c => E c)
    (fun c b hb => hE c b hb)
  have h1 : ∑ c : P, (E c).card = ∑ c ∈ P, (E c).card :=
    Finset.sum_coe_sort P (fun c => (E c).card)
  have h2 : (Finset.univ.biUnion fun c : P => E c) = P.biUnion E := by
    ext b
    simp
  rw [h1, h2, Fintype.card_coe] at h
  exact h

end RankO

end OpenTanuki.Coding
