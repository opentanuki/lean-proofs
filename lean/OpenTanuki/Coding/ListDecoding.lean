import OpenTanuki.Coding.GenericIntersection
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! List decoding of generic Reed-Solomon codes: Theorem 1.5 of J. Brakensiek, S. Gopi and
V. Makam, arXiv:2206.05256v4, in the form LD-MDS(L) for every `L` (Definition 1.9 and
Corollary 1.15 there), over an arbitrary field, and its reformulation as a bound on the overlap
of agreement sets.

Let `a_b` (`b ∈ U`) be distinct points of a field `K`, let `p ≤ |U|`, and put `m = |U| - p`. For
`b ∈ U` let `λ_b = ∏_{b' ≠ b} (a_b - a_{b'})⁻¹`. By Lagrange interpolation,
`∑ b ∈ U, λ_b g(a_b)` is the coefficient of `X ^ (|U| - 1)` in every polynomial `g` of degree less
than `|U|`. Hence `∑ b ∈ U, λ_b r(a_b) h(a_b) = 0` whenever `r` has degree less than `p` and `h`
has degree less than `m`. This is the duality of Reed-Solomon codes (Proposition 4.4 of the
paper): the dual of the Reed-Solomon code of dimension `p` is the generalized Reed-Solomon code
of dimension `m` with column multipliers `λ_b`. The syndrome of a vector `y` is the linear form
`h ↦ ∑ b ∈ U, λ_b y_b h(a_b)` on the polynomials of degree less than `m`. Codewords have zero
syndrome, and a nonzero vector supported on at most `m` coordinates of `U` has nonzero syndrome.

LD-MDS(L) says that no word lies within total distance `L m` of `L + 1` distinct codewords. The
proof follows Proposition 4.2 and Claim 4.3 of the paper. Assume `L + 1` distinct vectors
`u_c`, supported on sets `J_c ⊆ U`, have equal syndromes and total weight at most `L m`. If some
`|J_c| ≥ m`, drop `u_c` and induct. Otherwise the syndrome images of the vectors supported on the
`J_c` meet in a subspace of dimension at most `m - dim ∑ c, V_m(J_c)`, since that sum annihilates
them. The intersection formula for the dual code evaluates this bound through a partition
`Q`. The intersection over the parts of `Q` has at least the same dimension. Therefore the two
intersections coincide, and the vectors indexed by one part are equal. This contradicts
distinctness, since `Q` cannot consist of singletons. The argument needs only the lower bound of
the intersection formula, so it holds at any points satisfying it. These include the generic
points.

For distinct polynomials `r_c` (`c ∈ κ`, `|κ| = g ≥ 2`) of degree less than `p` over
`K = F(a_b : b ∈ σ)`, a word `l`, and sets `E_c` of indices `b` with `r_c(a_b) = l_b`, write
`S = ∑ c, |E_c|` and `R = |⋃ c, E_c|`. The overlap bound states `S - R ≤ (g - 1) p - 1`. It
follows from LD-MDS(g - 1) on the coordinates `⋃ c, E_c` when `R ≥ p`, and from counting
otherwise. -/

open Polynomial Module

namespace OpenTanuki.Coding

/-! ## The residue pairing of Reed-Solomon codes -/

section Lagrange

variable {K : Type*} [Field K] {σ : Type*} [DecidableEq σ]

/-- For distinct points `a_b` (`b ∈ U`) and a polynomial `g` of degree less than `|U|`, the sum
`∑ b ∈ U, g(a_b) / ∏_{b' ≠ b} (a_b - a_{b'})` is the coefficient of `X ^ (|U| - 1)` in `g`. -/
theorem sum_nodalWeight_mul_eval (U : Finset σ) (a : σ → K) (hinj : Set.InjOn a U) {g : K[X]}
    (hg : g.degree < U.card) :
    ∑ b ∈ U, Lagrange.nodalWeight U a b * g.eval (a b) = g.coeff (U.card - 1) := by
  conv_rhs => rw [Lagrange.eq_interpolate hinj hg, Lagrange.interpolate_apply, finsetSum_coeff]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [coeff_C_mul, Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hb,
    ← Lagrange.nodal_erase_eq_nodal_div hb, coeff_C_mul]
  have hdeg : (Lagrange.nodal (U.erase b) a).natDegree = U.card - 1 := by
    rw [Lagrange.natDegree_nodal, Finset.card_erase_of_mem hb]
  have hlc : (Lagrange.nodal (U.erase b) a).coeff (U.card - 1) = 1 := by
    rw [← hdeg]
    exact Lagrange.nodal_monic
  rw [hlc, mul_one, mul_comm]

/-- The duality of Reed-Solomon codes in the form used here (Proposition 4.4 of
arXiv:2206.05256v4): for distinct points `a_b` (`b ∈ U`), a polynomial `r` of degree less than `p`
and a polynomial `h` of degree less than `|U| - p`,
`∑ b ∈ U, r(a_b) h(a_b) / ∏_{b' ≠ b} (a_b - a_{b'}) = 0`. -/
theorem sum_nodalWeight_mul_eval_mul_eq_zero (U : Finset σ) (a : σ → K) (hinj : Set.InjOn a U)
    {p : ℕ} {r h : K[X]} (hr : r ∈ degreeLT K p) (hh : h ∈ degreeLT K (U.card - p)) :
    ∑ b ∈ U, Lagrange.nodalWeight U a b * r.eval (a b) * h.eval (a b) = 0 := by
  rw [mem_degreeLT] at hr hh
  by_cases hr0 : r = 0
  · simp [hr0]
  by_cases hh0 : h = 0
  · simp [hh0]
  have hr' : r.natDegree < p := by rwa [degree_eq_natDegree hr0, Nat.cast_lt] at hr
  have hh' : h.natDegree < U.card - p := by rwa [degree_eq_natDegree hh0, Nat.cast_lt] at hh
  have hrh : (r * h).natDegree < U.card - 1 := by
    rw [natDegree_mul hr0 hh0]; omega
  have hdeg : (r * h).degree < U.card := by
    rw [degree_eq_natDegree (mul_ne_zero hr0 hh0), Nat.cast_lt]; omega
  have := sum_nodalWeight_mul_eval U a hinj hdeg
  rw [coeff_eq_zero_of_natDegree_lt hrh] at this
  rw [← this]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [eval_mul, mul_assoc]

end Lagrange

section Pairing

variable {K : Type*} [Field K] {σ : Type*} [DecidableEq σ]

/-- The vectors `y : σ → K` that vanish outside a finite set `J`. -/
def suppSpace (K : Type*) [Field K] (J : Finset σ) : Submodule K (σ → K) where
  carrier := {y | ∀ b ∉ J, y b = 0}
  add_mem' hx hy b hb := by simp [hx b hb, hy b hb]
  zero_mem' _ _ := rfl
  smul_mem' c x hx b hb := by simp [hx b hb]

omit [DecidableEq σ] in
theorem suppSpace_mono {J J' : Finset σ} (h : J ⊆ J') : suppSpace K J ≤ suppSpace K J' :=
  fun _ hy b hb => hy b fun hbJ => hb (h hbJ)

theorem le_finrank_suppSpace [Fintype σ] (J : Finset σ) : J.card ≤ finrank K (suppSpace K J) := by
  let e : J → suppSpace K J := fun b => ⟨Pi.single (b : σ) 1, fun b' hb' => by
    have : b' ≠ (b : σ) := fun h => hb' (h ▸ b.2)
    simp [this]⟩
  have hli : LinearIndependent K e := by
    have h0 : LinearIndependent K (fun b : J => (Pi.single (b : σ) (1 : K) : σ → K)) :=
      (Pi.linearIndependent_single_one σ K).comp _ Subtype.val_injective
    exact LinearIndependent.of_comp (suppSpace K J).subtype h0
  have := hli.fintype_card_le_finrank
  simpa using this

/-- The syndrome map of the generalized Reed-Solomon code dual to the Reed-Solomon code of
dimension `p` on the points `a_b` (`b ∈ U`): a vector `y` is sent to the linear form
`h ↦ ∑ b ∈ U, y_b h(a_b) / ∏_{b' ≠ b} (a_b - a_{b'})` on the polynomials of degree less than
`m`. -/
noncomputable def syndrome (U : Finset σ) (a : σ → K) (m : ℕ) :
    (σ → K) →ₗ[K] Module.Dual K (degreeLT K m) :=
  LinearMap.mk₂ K (fun y h => ∑ b ∈ U, Lagrange.nodalWeight U a b * y b * (h : K[X]).eval (a b))
    (fun y y' h => by simp [mul_add, add_mul, Finset.sum_add_distrib])
    (fun c y h => by simp [Finset.mul_sum, mul_left_comm, mul_assoc])
    (fun y h h' => by simp [mul_add, Finset.sum_add_distrib])
    (fun c y h => by simp [Finset.mul_sum, mul_left_comm])

theorem syndrome_apply (U : Finset σ) (a : σ → K) (m : ℕ) (y : σ → K) (h : degreeLT K m) :
    syndrome U a m y h = ∑ b ∈ U, Lagrange.nodalWeight U a b * y b * (h : K[X]).eval (a b) :=
  rfl

/-- Codewords have zero syndrome. -/
theorem syndrome_eval_eq_zero (U : Finset σ) (a : σ → K) (hinj : Set.InjOn a U) {p : ℕ}
    {r : K[X]} (hr : r ∈ degreeLT K p) : syndrome U a (U.card - p) (fun b => r.eval (a b)) = 0 := by
  ext h
  rw [syndrome_apply, sum_nodalWeight_mul_eval_mul_eq_zero U a hinj hr h.2]
  rfl

/-- The syndrome map is injective on the vectors supported on a set `J ⊆ U` of at most `m`
elements. -/
theorem eq_zero_of_syndrome_eq_zero (U : Finset σ) (a : σ → K) (hinj : Set.InjOn a U) {m : ℕ}
    {J : Finset σ} (hJU : J ⊆ U) (hJm : J.card ≤ m) {y : σ → K} (hy : y ∈ suppSpace K J)
    (h0 : syndrome U a m y = 0) : y = 0 := by
  funext b0
  by_cases hb0 : b0 ∈ J
  · have hinjJ : Set.InjOn a J := hinj.mono hJU
    have hdeg : Lagrange.basis J a b0 ∈ degreeLT K m := by
      rw [mem_degreeLT, Lagrange.degree_basis hinjJ hb0]
      have := Finset.card_pos.mpr ⟨b0, hb0⟩
      exact_mod_cast (by omega : J.card - 1 < m)
    have h1 := congrArg (fun φ => φ ⟨Lagrange.basis J a b0, hdeg⟩) h0
    simp only [syndrome_apply, LinearMap.zero_apply] at h1
    rw [Finset.sum_eq_single b0] at h1
    · rw [Lagrange.eval_basis_self hinjJ hb0, mul_one] at h1
      exact (mul_eq_zero.mp h1).resolve_left (Lagrange.nodalWeight_ne_zero hinj (hJU hb0))
    · intro b _ hb
      by_cases hbJ : b ∈ J
      · rw [Lagrange.eval_basis_of_ne (Ne.symm hb) hbJ, mul_zero]
      · rw [hy b hbJ, mul_zero, zero_mul]
    · intro h; exact absurd (hJU hb0) h
  · exact hy b0 hb0

end Pairing

/-! ## Two dimension bounds -/

section Dimension

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The intersection of `s` subspaces of a finite-dimensional space `V` has dimension at least
the sum of their dimensions minus `(s - 1) dim V`. -/
theorem sum_finrank_add_le_finrank_iInf {ι : Type*} [DecidableEq ι] (W : ι → Submodule K V)
    (Q : Finset ι) :
    ∑ P ∈ Q, finrank K (W P) + finrank K V ≤
      finrank K ↥(⨅ P ∈ Q, W P) + Q.card * finrank K V := by
  induction Q using Finset.induction_on with
  | empty =>
    have : (⨅ P ∈ (∅ : Finset ι), W P) = ⊤ := by simp
    rw [this, finrank_top]
    simp
  | insert P Q hP ih =>
    rw [Finset.sum_insert hP, Finset.card_insert_of_notMem hP, Finset.iInf_insert]
    have h := Submodule.finrank_sup_add_finrank_inf_eq (W P) (⨅ P ∈ Q, W P)
    have h2 := Submodule.finrank_le (W P ⊔ ⨅ P ∈ Q, W P)
    have e : (Q.card + 1) * finrank K V = Q.card * finrank K V + finrank K V := by ring
    omega

/-- A subspace `W` of the dual of `V` and a subspace `Z` of `V` annihilated by `W` have dimensions
adding up to at most `dim V`. -/
theorem finrank_add_finrank_le_of_annihilates (W : Submodule K (Module.Dual K V))
    (Z : Submodule K V) (h : ∀ z ∈ Z, ∀ φ ∈ W, φ z = 0) :
    finrank K W + finrank K Z ≤ finrank K V := by
  have hZ : Z ≤ W.dualCoannihilator := fun z hz =>
    (Submodule.mem_dualCoannihilator z).mpr fun φ hφ => h z hz φ hφ
  have := Subspace.finrank_add_finrank_dualCoannihilator_eq W
  have := Submodule.finrank_mono hZ
  omega

end Dimension

universe u

section ListDecoding

variable {F : Type*} [Field F] {σ : Type*} [Fintype σ] [DecidableEq σ]

open Classical in
/-- The set of coordinates `b ∈ U` at which `y b ≠ 0`. -/
noncomputable def suppOn (U : Finset σ) {K : Type*} [Zero K] (y : σ → K) : Finset σ :=
  U.filter fun b => y b ≠ 0

/-- The number of coordinates `b ∈ U` at which `y b ≠ 0`. -/
noncomputable def wtOn (U : Finset σ) {K : Type*} [Zero K] (y : σ → K) : ℕ :=
  (suppOn U y).card

omit [Fintype σ] [DecidableEq σ] in
theorem mem_suppOn {U : Finset σ} {K : Type*} [Zero K] {y : σ → K} {b : σ} :
    b ∈ suppOn U y ↔ b ∈ U ∧ y b ≠ 0 := by
  classical
  simp [suppOn]

omit [Fintype σ] [DecidableEq σ] in
theorem suppOn_subset (U : Finset σ) {K : Type*} [Zero K] (y : σ → K) : suppOn U y ⊆ U :=
  fun _ hb => (mem_suppOn.mp hb).1

theorem finrank_map_of_injOn {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (p : Submodule K V)
    (h : ∀ x ∈ p, f x = 0 → x = 0) : finrank K (p.map f) = finrank K p := by
  have hinj : Function.Injective (f ∘ₗ p.subtype) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    have := h x.1 x.2 hx
    simp only [Submodule.mem_bot]
    exact Subtype.ext this
  rw [← LinearMap.finrank_range_of_inj hinj, LinearMap.range_comp, Submodule.range_subtype]

/-- The lower bound of the intersection formula for the points `a_j`, in degree `m`: for every
finite family of sets `J c` of at most `m` elements, some partition `Q` of the index set
satisfies `∑ P ∈ Q, (m - |J_P|) ≤ dim ∑ c, V_m(J c)`, where `V_m(J)` is the space of the
polynomials of degree less than `m` vanishing at the points `a_j` with `j ∈ J`. Generic points
satisfy it in every degree, by the intersection formula. -/
def IntersectionLowerBound {K : Type*} [Field K] (a : σ → K) (m : ℕ) : Prop :=
  ∀ (κ : Type u) [Fintype κ] [DecidableEq κ] (J : κ → Finset σ), (∀ c, (J c).card ≤ m) →
    ∃ Q, IsPartition Finset.univ Q ∧
      ∑ P ∈ Q, (m - (inter J P).card) ≤ finrank K ↥(⨆ c ∈ Finset.univ, rootSpace a m (setVec (J c)))

theorem intersectionLowerBound_genericPoint (m : ℕ) :
    IntersectionLowerBound.{u} (genericPoint F σ) m := by
  intro κ _ _ J hJ
  obtain ⟨Q, hQ, hμ⟩ := (finrank_iSup_setVec_eq_min (F := F) m J Finset.univ fun c _ => hJ c).2
  exact ⟨Q, hQ, hμ.ge⟩

/-- The core of Proposition 4.2 of arXiv:2206.05256v4 (with Claim 4.3), for the Reed-Solomon code
of dimension `p` on distinct points `a_b` (`b ∈ U`) whose dual satisfies the intersection
formula: there are no `n + 2` distinct vectors supported on `U` with equal syndromes and total
weight at most `(n + 1) (|U| - p)`. -/
theorem ldmds_core {K : Type*} [Field K] (U : Finset σ) (p : ℕ) (a : σ → K) (hinj : Set.InjOn a U)
    (hI : IntersectionLowerBound.{u} a (U.card - p)) (n : ℕ) :
    ∀ (κ : Type u) [Fintype κ] [DecidableEq κ], Fintype.card κ = n + 2 →
      ∀ u : κ → σ → K, Function.Injective u → (∀ c, u c ∈ suppSpace K U) →
        (∀ c c', syndrome U a (U.card - p) (u c) = syndrome U a (U.card - p) (u c')) →
        (n + 1) * (U.card - p) < ∑ c, wtOn U (u c) := by
  classical
  have hsupp : ∀ (y : σ → K), y ∈ suppSpace K U → y ∈ suppSpace K (suppOn U y) :=
    fun y hy b hb => by
      by_contra h
      exact hb (mem_suppOn.mpr ⟨by by_contra hbU; exact h (hy b hbU), h⟩)
  induction n with
  | zero =>
    intro κ _ _ hκ u hu hU hsyn
    obtain ⟨c₁, c₂, hne⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card κ)
    by_contra hle
    push Not at hle
    have hJ : (suppOn U (u c₁) ∪ suppOn U (u c₂)).card ≤ U.card - p := by
      have h1 := Finset.card_union_le (suppOn U (u c₁)) (suppOn U (u c₂))
      have h2 : wtOn U (u c₁) + wtOn U (u c₂) ≤ ∑ c, wtOn U (u c) := by
        have := Finset.sum_le_sum_of_subset (f := fun c => wtOn U (u c))
          (Finset.subset_univ {c₁, c₂})
        rwa [Finset.sum_pair hne] at this
      have e1 : wtOn U (u c₁) = (suppOn U (u c₁)).card := rfl
      have e2 : wtOn U (u c₂) = (suppOn U (u c₂)).card := rfl
      omega
    have hx : u c₁ - u c₂ ∈ suppSpace K (suppOn U (u c₁) ∪ suppOn U (u c₂)) :=
      Submodule.sub_mem _ (suppSpace_mono Finset.subset_union_left (hsupp _ (hU c₁)))
        (suppSpace_mono Finset.subset_union_right (hsupp _ (hU c₂)))
    have h0 : syndrome U a (U.card - p) (u c₁ - u c₂) = 0 := by rw [map_sub, hsyn c₁ c₂, sub_self]
    have := eq_zero_of_syndrome_eq_zero U a hinj
      (Finset.union_subset (suppOn_subset _ _) (suppOn_subset _ _)) hJ hx h0
    exact hne (hu (sub_eq_zero.mp this))
  | succ n ih =>
    intro κ _ _ hκ u hu hU hsyn
    by_contra hle
    push Not at hle
    by_cases hbig : ∃ c₀, U.card - p ≤ wtOn U (u c₀)
    · obtain ⟨c₀, hc₀⟩ := hbig
      have hcard : Fintype.card {c // c ≠ c₀} = n + 2 := by
        simp only [ne_eq]
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hκ]
        omega
      have h := ih {c // c ≠ c₀} hcard (fun c => u c.1) (hu.comp Subtype.val_injective)
        (fun c => hU c.1) (fun c c' => hsyn c.1 c'.1)
      have hsplit := Fintype.sum_eq_add_sum_subtype_ne (fun c => wtOn U (u c)) c₀
      have e : (n + 1 + 1) * (U.card - p) = (n + 1) * (U.card - p) + (U.card - p) := by ring
      omega
    push Not at hbig
    have hJU : ∀ c, suppOn U (u c) ⊆ U := fun c => suppOn_subset _ _
    have hJm : ∀ c, (suppOn U (u c)).card < U.card - p := hbig
    have huJ : ∀ c, u c ∈ suppSpace K (suppOn U (u c)) := fun c => hsupp _ (hU c)
    have hκ1 : 1 < Fintype.card κ := by omega
    obtain ⟨c₁, c₂, hne⟩ := Fintype.exists_pair_of_one_lt_card hκ1
    have hz₀c : ∀ c, syndrome U a (U.card - p) (u c) = syndrome U a (U.card - p) (u c₁) :=
      fun c => hsyn c c₁
    have hz₀ne : syndrome U a (U.card - p) (u c₁) ≠ 0 := by
      intro h0
      have e : ∀ c, u c = 0 := fun c =>
        eq_zero_of_syndrome_eq_zero U a hinj (hJU c) (hJm c).le (huJ c) ((hz₀c c).trans h0)
      exact hne (hu ((e c₁).trans (e c₂).symm))
    -- the lower bound of the intersection formula for the dual code
    obtain ⟨Q, hQ, hμ⟩ := hI κ (fun c => suppOn U (u c)) fun c => (hJm c).le
    have hFD : FiniteDimensional K (Module.Dual K (degreeLT K (U.card - p))) := inferInstance
    have hupper : finrank K ↥(⨅ c ∈ Finset.univ,
          (suppSpace K (suppOn U (u c))).map (syndrome U a (U.card - p))) +
        finrank K ↥(⨆ c ∈ Finset.univ, rootSpace a (U.card - p) (setVec (suppOn U (u c)))) ≤
          U.card - p := by
      set Wall := ⨅ c ∈ Finset.univ,
          (suppSpace K (suppOn U (u c))).map (syndrome U a (U.card - p)) with hWall
      have hle : (⨆ c ∈ Finset.univ, rootSpace a (U.card - p) (setVec (suppOn U (u c)))) ≤
          (Wall.dualCoannihilator).map (degreeLT K (U.card - p)).subtype := by
        refine iSup₂_le fun c _ f hf => ?_
        have hfm : f ∈ degreeLT K (U.card - p) := rootSpace_le_degreeLT a _ _ hf
        refine ⟨⟨f, hfm⟩, (Submodule.mem_dualCoannihilator _).mpr fun φ hφ => ?_, rfl⟩
        have hφc : φ ∈ (suppSpace K (suppOn U (u c))).map (syndrome U a (U.card - p)) :=
          (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hφ c) (Finset.mem_univ c)
        obtain ⟨y, hy, rfl⟩ := hφc
        rw [syndrome_apply]
        refine Finset.sum_eq_zero fun b _ => ?_
        by_cases hb : b ∈ suppOn U (u c)
        · have h1 : 1 ≤ setVec (suppOn U (u c)) b := by simp [setVec, hb]
          rw [eval_eq_zero_of_mem_rootSpace a h1 hf, mul_zero]
        · rw [hy b hb, mul_zero, zero_mul]
      have hFD2 : FiniteDimensional K
          ↥((Wall.dualCoannihilator).map (degreeLT K (U.card - p)).subtype) :=
        Submodule.finiteDimensional_of_le (Submodule.map_subtype_le _ _)
      have h1 := Submodule.finrank_mono hle
      have h2 : finrank K ↥((Wall.dualCoannihilator).map (degreeLT K (U.card - p)).subtype) =
          finrank K Wall.dualCoannihilator :=
        (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).finrank_eq.symm
      have h3 := Subspace.finrank_add_finrank_dualCoannihilator_eq Wall
      rw [finrank_degreeLT] at h3
      omega
    have hz₀mem : syndrome U a (U.card - p) (u c₁) ∈ ⨅ c ∈ Finset.univ,
        (suppSpace K (suppOn U (u c))).map (syndrome U a (U.card - p)) := by
      refine (Submodule.mem_iInf _).mpr fun c => (Submodule.mem_iInf _).mpr fun _ => ?_
      exact ⟨u c, huJ c, hz₀c c⟩
    have hWall1 : 1 ≤ finrank K ↥(⨅ c ∈ Finset.univ,
        (suppSpace K (suppOn U (u c))).map (syndrome U a (U.card - p))) := by
      by_contra h0
      have := Submodule.finrank_eq_zero.mp (by omega : finrank K ↥(⨅ c ∈ Finset.univ,
        (suppSpace K (suppOn U (u c))).map (syndrome U a (U.card - p))) = 0)
      rw [this] at hz₀mem
      exact hz₀ne ((Submodule.mem_bot K).mp hz₀mem)
    have hPk : ∀ P ∈ Q, (inter (fun c => suppOn U (u c)) P).card < U.card - p := fun P hP => by
      obtain ⟨c, hc⟩ := hQ.nonempty P hP
      exact (card_inter_le hc).trans_lt (hJm c)
    have hlower : U.card - p ≤ finrank K ↥(⨅ P ∈ Q,
          (suppSpace K (inter (fun c => suppOn U (u c)) P)).map (syndrome U a (U.card - p))) +
        ∑ P ∈ Q, (U.card - p - (inter (fun c => suppOn U (u c)) P).card) := by
      have h := sum_finrank_add_le_finrank_iInf
        (fun P => (suppSpace K (inter (fun c => suppOn U (u c)) P)).map
          (syndrome U a (U.card - p))) Q
      rw [Subspace.dual_finrank_eq, finrank_degreeLT] at h
      have hP : ∀ P ∈ Q, (inter (fun c => suppOn U (u c)) P).card ≤
          finrank K ((suppSpace K (inter (fun c => suppOn U (u c)) P)).map
            (syndrome U a (U.card - p))) := fun P hP => by
        obtain ⟨c, hc⟩ := hQ.nonempty P hP
        rw [finrank_map_of_injOn]
        · exact le_finrank_suppSpace _
        · intro y hy h0
          exact eq_zero_of_syndrome_eq_zero U a hinj ((inter_subset hc).trans (hJU c))
            (hPk P hP).le hy h0
      have h2 := Finset.sum_le_sum hP
      have h3 := sum_const_sub (s := Q) (f := fun P => (inter (fun c => suppOn U (u c)) P).card)
        (c := U.card - p) fun P hP => (hPk P hP).le
      have e : Q.card * (U.card - p) = Q.card * (U.card - p) := rfl
      omega
    have hWQ : (⨅ P ∈ Q,
          (suppSpace K (inter (fun c => suppOn U (u c)) P)).map (syndrome U a (U.card - p))) ≤
        ⨅ c ∈ Finset.univ, (suppSpace K (suppOn U (u c))).map (syndrome U a (U.card - p)) := by
      refine le_iInf₂ fun c _ => ?_
      obtain ⟨P, hP, hcP⟩ := hQ.exists_mem (Finset.mem_univ c)
      exact (iInf₂_le P hP).trans (Submodule.map_mono (suppSpace_mono (inter_subset hcP)))
    have hEq := Submodule.eq_of_le_of_finrank_le hWQ (by omega)
    rw [← hEq] at hz₀mem
    by_cases hsing : ∀ P ∈ Q, P.card = 1
    · -- all parts are singletons: then the bound exceeds the dimension
      have hμ' : ∑ P ∈ Q, (U.card - p - (inter (fun c => suppOn U (u c)) P).card) =
          ∑ c, (U.card - p - (suppOn U (u c)).card) := by
        rw [hQ.sum_eq (fun c => U.card - p - (suppOn U (u c)).card)]
        refine Finset.sum_congr rfl fun P hP => ?_
        obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp (hsing P hP)
        rw [inter_singleton, Finset.sum_singleton]
      have h1 : ∑ c, (U.card - p - (suppOn U (u c)).card) + ∑ c, (suppOn U (u c)).card =
          Fintype.card κ * (U.card - p) := by
        rw [← Finset.sum_add_distrib, Finset.sum_const_nat fun c _ =>
          Nat.sub_add_cancel (hJm c).le, Finset.card_univ]
      have e : Fintype.card κ * (U.card - p) = (n + 1 + 1) * (U.card - p) + (U.card - p) := by
        rw [hκ]; ring
      have h2 : ∑ c, (suppOn U (u c)).card = ∑ c, wtOn U (u c) := rfl
      omega
    · push Not at hsing
      obtain ⟨P, hP, hP1⟩ := hsing
      have hP2 : 1 < P.card := by
        have := Finset.card_pos.mpr (hQ.nonempty P hP); omega
      obtain ⟨c, hc, c', hc', hcc'⟩ := Finset.one_lt_card.mp hP2
      obtain ⟨y, hy, hyz⟩ := (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hz₀mem P) hP
      have key : ∀ d ∈ P, u d = y := fun d hd => by
        have h0 : syndrome U a (U.card - p) (u d - y) = 0 := by
          rw [map_sub, hz₀c d, hyz, sub_self]
        have hmem : u d - y ∈ suppSpace K (suppOn U (u d)) :=
          Submodule.sub_mem _ (huJ d) (suppSpace_mono (inter_subset hd) hy)
        exact sub_eq_zero.mp
          (eq_zero_of_syndrome_eq_zero U a hinj (hJU d) (hJm d).le hmem h0)
      exact hcc' (hu ((key c hc).trans (key c' hc').symm))

end ListDecoding

section Theorem15

variable {F : Type*} [Field F] {σ : Type*} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] [DecidableEq σ] in
theorem suppOn_congr {U : Finset σ} {K : Type*} [Zero K] {y y' : σ → K}
    (h : ∀ b ∈ U, y b = y' b) : suppOn U y = suppOn U y' := by
  ext b
  rw [mem_suppOn, mem_suppOn]
  exact ⟨fun ⟨hb, hy⟩ => ⟨hb, h b hb ▸ hy⟩, fun ⟨hb, hy⟩ => ⟨hb, (h b hb).symm ▸ hy⟩⟩

/-- Theorem 1.5 of arXiv:2206.05256v4, in the form LD-MDS(L) for every `L` (Definition 1.9 and
Corollary 1.15 there), over an arbitrary field. Let `a_b` (`b ∈ σ`) be the variables of the field
`K = F(a_b : b ∈ σ)` of rational functions, let `U` be a finite set of indices, and consider the
Reed-Solomon code of dimension `p` on the points `a_b` with `b ∈ U`. Let `r_c` (`c ∈ κ`, with
`|κ| = L + 1 ≥ 2`) be polynomials of degree less than `p` whose codewords `(r_c(a_b))_{b ∈ U}` are
pairwise distinct, and let `y : σ → K` be any word. Then
`∑ c, #{b ∈ U | r_c(a_b) ≠ y_b} > L (|U| - p)`, where the difference `|U| - p` is truncated at
zero. For `|U| < p` the statement says that some codeword differs from `y`. -/
theorem genericRS_ldmds (U : Finset σ) (p : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hκ : 2 ≤ Fintype.card κ) (r : κ → (FractionRing (MvPolynomial σ F))[X])
    (hr : ∀ c, r c ∈ degreeLT _ p)
    (hdist : ∀ c c', (∀ b ∈ U, (r c).eval (genericPoint F σ b) =
      (r c').eval (genericPoint F σ b)) → c = c')
    (y : σ → FractionRing (MvPolynomial σ F)) :
    (Fintype.card κ - 1) * (U.card - p) <
      ∑ c, wtOn U (fun b => (r c).eval (genericPoint F σ b) - y b) := by
  classical
  set a := genericPoint F σ
  have hinj : Set.InjOn a U := (genericPoint_injective F).injOn
  let u : κ → σ → FractionRing (MvPolynomial σ F) :=
    fun c b => if b ∈ U then (r c).eval (a b) - y b else 0
  have hU : ∀ c, u c ∈ suppSpace _ U := fun c b hb => by simp [u, hb]
  have hu : Function.Injective u := fun c c' h => hdist c c' fun b hb => by
    have := congrFun h b
    simp only [u, hb, ↓reduceIte] at this
    exact sub_left_injective this
  have hsyn : ∀ c c', syndrome U a (U.card - p) (u c) = syndrome U a (U.card - p) (u c') := by
    have key : ∀ c, syndrome U a (U.card - p) (u c) =
        - syndrome U a (U.card - p) y := fun c => by
      ext h
      rw [syndrome_apply, LinearMap.neg_apply, syndrome_apply, ← Finset.sum_neg_distrib]
      have h0 := sum_nodalWeight_mul_eval_mul_eq_zero U a hinj (hr c) h.2
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← h0]
      refine Finset.sum_congr rfl fun b hb => ?_
      simp only [u, hb, ↓reduceIte]
      ring
    exact fun c c' => (key c).trans (key c').symm
  have hcard : Fintype.card κ = (Fintype.card κ - 2) + 2 := by omega
  have h := ldmds_core U p a hinj (intersectionLowerBound_genericPoint _) (Fintype.card κ - 2)
    κ hcard u hu hU hsyn
  have hw : ∀ c, wtOn U (u c) = wtOn U (fun b => (r c).eval (a b) - y b) := fun c => by
    unfold wtOn
    rw [suppOn_congr (y' := fun b => (r c).eval (a b) - y b) fun b hb => by simp [u, hb]]
  simp only [hw] at h
  have e : Fintype.card κ - 2 + 1 = Fintype.card κ - 1 := by omega
  rwa [e] at h

/-- The overlap bound for agreement sets of generic Reed-Solomon codes, a reformulation of
Theorem 1.5 of arXiv:2206.05256v4 with list size `g - 1`. Let `a_b` (`b ∈ σ`) be the variables of
`K = F(a_b : b ∈ σ)`, and let `r_c` (`c ∈ κ`, `|κ| = g ≥ 2`) be pairwise distinct polynomials of
degree less than `p` over `K`. Let `l : σ → K` be a word, and let `E_c` be sets of indices `b` with
`r_c(a_b) = l_b`. Write `S = ∑ c, |E_c|` and `R = |⋃ c, E_c|`. Then the overlap `O = S - R`
satisfies `O ≤ (g - 1) p - 1`, that is, `S + 1 ≤ R + (g - 1) p`. -/
theorem genericRS_overlap (p : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hκ : 2 ≤ Fintype.card κ) (r : κ → (FractionRing (MvPolynomial σ F))[X])
    (hr : ∀ c, r c ∈ degreeLT _ p) (hinj : Function.Injective r)
    (l : σ → FractionRing (MvPolynomial σ F)) (E : κ → Finset σ)
    (hE : ∀ c, ∀ b ∈ E c, (r c).eval (genericPoint F σ b) = l b) :
    ∑ c, (E c).card + 1 ≤ (Finset.univ.biUnion E).card + (Fintype.card κ - 1) * p := by
  classical
  set U := Finset.univ.biUnion E
  have hEU : ∀ c, E c ⊆ U := fun c => Finset.subset_biUnion_of_mem E (Finset.mem_univ c)
  have hER : ∀ c, (E c).card ≤ U.card := fun c => Finset.card_le_card (hEU c)
  have hsum : ∑ c, (U.card - (E c).card) + ∑ c, (E c).card = (Fintype.card κ) * U.card := by
    rw [← Finset.sum_add_distrib, Finset.sum_const_nat fun c _ => Nat.sub_add_cancel (hER c),
      Finset.card_univ]
  have e1 : (Fintype.card κ) * U.card = ((Fintype.card κ) - 1) * U.card + U.card := by
    conv_lhs => rw [show Fintype.card κ = Fintype.card κ - 1 + 1 by omega]
    ring
  by_cases hRp : U.card < p
  · have h1 : ((Fintype.card κ) - 1) * (U.card + 1) ≤ ((Fintype.card κ) - 1) * p := Nat.mul_le_mul_left _ hRp
    have e2 : ((Fintype.card κ) - 1) * (U.card + 1) = ((Fintype.card κ) - 1) * U.card + ((Fintype.card κ) - 1) := by ring
    omega
  push Not at hRp
  have hinjU : Set.InjOn (genericPoint F σ) U := (genericPoint_injective F).injOn
  have hdist : ∀ c c', (∀ b ∈ U, (r c).eval (genericPoint F σ b) =
      (r c').eval (genericPoint F σ b)) → c = c' := fun c c' h => by
    refine hinj (Polynomial.eq_of_degrees_lt_of_eval_index_eq (s := U) hinjU ?_ ?_ h)
    · exact (mem_degreeLT.mp (hr c)).trans_le (by exact_mod_cast hRp)
    · exact (mem_degreeLT.mp (hr c')).trans_le (by exact_mod_cast hRp)
  have h := genericRS_ldmds U p hκ r hr hdist l
  have hle : ∀ c, wtOn U (fun b => (r c).eval (genericPoint F σ b) - l b) ≤
      U.card - (E c).card := fun c => by
    rw [← Finset.card_sdiff_of_subset (hEU c)]
    refine Finset.card_le_card fun b hb => ?_
    obtain ⟨hbU, hb0⟩ := mem_suppOn.mp hb
    refine Finset.mem_sdiff.mpr ⟨hbU, fun hbE => hb0 ?_⟩
    simp [hE c b hbE]
  have h2 := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hle c
  have e3 : ((Fintype.card κ) - 1) * (U.card - p) = ((Fintype.card κ) - 1) * U.card - ((Fintype.card κ) - 1) * p := Nat.mul_sub _ _ _
  have h4 : ((Fintype.card κ) - 1) * p ≤ ((Fintype.card κ) - 1) * U.card := Nat.mul_le_mul_left _ hRp
  omega

end Theorem15

end OpenTanuki.Coding
