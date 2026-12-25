import OpenTanuki.Additivity.ExplicitPair.StripBounds.QuotientSeeds

/-!
# Strip bounds: the recurrence of restored images with seeds from quotient boxes

Fix a side `s` and maps `L_i` over the algebraic closure `F` of `ℚ(z)`, with profile
`p = (rank L_0, rank L_1, rank L_2)` and coranks `f_i = n_i - p_i`. The recurrence of restored images
(`StripBounds/ImageRecurrence.lean`) bounds the rank of the frozen derivative in the directions of
all factors from below, starting from the projected tangent seed at the state `(0, 0, 0)`. This
module allows the larger seed `seedBound p w` at every state `w ≤ p`. It is the largest of

* the projected tangent seed `1851 + ∏ f_i - ∏ n_i` and the bottom value without a retained mode at
  the widths `f_i`, at the state `(0, 0, 0)`;
* the bottom value of the start of mode `i` with `k` restored directions (`modeStart`), at the state
  `k e_i`, for every mode `i` and every `k ≤ p_i`.

With these seeds, a strip system whose nodes are `0, 1, …, p_i` and whose pair bounds are at most
the split bounds has value at most the rank of the frozen derivative
(`value_le_rank_frozenFull_of_seedBound`).

**Proof.** The coordinates of the boxes are those of `StripBounds/ImageRecurrence.lean`: an
annihilator `Φ_i` of the image of `L_i` followed by a generic flag `Γ_i` over `ℚ` whose first `p_i`
rows `B_i` are independent on that image. The rows `B_i` give quotient charts `A_i`, `B_i`, `H_i`
(`exists_quotientChart`). At the state `k e_i`, the box retains `Φ_j v` in the modes `j ≠ i` and
`(Φ_i v, Γ_{i, < k} v)` in mode `i`. These matrices have the kernels of the quotient maps
`Ψ_j = A_j - H_j B_j` and of the partial quotient `P_k` of mode `i`, so they differ from them by
invertible factors (`exists_isUnit_stackRows_eq_quotientMap`,
`exists_isUnit_stackRows_eq_partialQuotient`), and the box has the dimension of the projection of
the frozen derivative by `Ψ_j` and `P_k` (`finrank_map_transformLin_le_box`). That projection
contains the tangent space at the quotient factors and the partial quotient factor
(`cpTangent_le_map_frozenSpan`), which bounds the bottom value of the start
(`StripBounds/QuotientSeeds.lean`). The case `k = 0` with the quotient factors in all modes gives
the bottom value without a retained mode. The steps and the tables are those of
`value_le_rank_frozenFull`.

The seeds `imageSeed` of the profile checks without a retained mode are at most the seed bound,
since every extra start of `extraSeeds` is a start of some mode (`imageSeed_le_seedBound`). Hence the
recurrence with split pair bounds and those seeds is also a lower bound
(`value_splitImageSeeds_le_rank_frozenFull`).
-/

namespace OpenTanuki.Additivity.ExplicitPair.StripBound

open Matrix Module OpenTanuki OpenTanuki.Additivity.ExplicitPair.ProfileCheck

/-! ## The seed bound -/

/-- The starts of all modes: the start of mode `i` with `k` restored directions, for the modes
`i < 3` and `k ≤ p_i`. -/
def allStarts (p : Profile) : List ExtraSeed :=
  (List.range 3).flatMap fun i => (List.range (p.get i + 1)).map (modeStart p i)

/-- The seed bound of the recurrence of restored images of profile `p` at the state `w`: the
largest of the projected tangent seed `1851 + ∏ f_i - ∏ n_i` and of the bottom value without a
retained mode at the widths `f_i`, if `w` is the start, and of the bottom values of the starts of
all modes sitting at `w`. -/
def seedBound (p w : Profile) : ℕ :=
  maxList (((((0, 0, 0) : Profile), tangentSeed p) ::
    (((0, 0, 0) : Profile), bottom 2200 2116 p (stripWidths p none) none 0) ::
      (allStarts p).map fun e =>
        (e.state, bottom 2200 2116 e.caps e.widths (some e.mode) e.source)).filterMap
    fun e => if e.1 = w then some e.2 else none)

/-- A bound for the seed bound. If `M (0, 0, 0)` is at least the projected tangent seed and the
bottom value without a retained mode, and `M` at the state of every start is at least its bottom
value, then the seed bound is at most `M` everywhere. -/
theorem seedBound_le {p : Profile} {M : Profile → ℕ} (h₁ : tangentSeed p ≤ M (0, 0, 0))
    (h₂ : bottom 2200 2116 p (stripWidths p none) none 0 ≤ M (0, 0, 0))
    (h₃ : ∀ i < 3, ∀ k ≤ p.get i, bottom 2200 2116 (modeStart p i k).caps
      (modeStart p i k).widths (some i) (modeStart p i k).source ≤ M (modeStart p i k).state)
    (w : Profile) : seedBound p w ≤ M w := by
  refine maxList_le fun v hv => ?_
  obtain ⟨e, he, hev⟩ := List.mem_filterMap.mp hv
  split_ifs at hev with hw
  · cases hev
    subst hw
    rcases List.mem_cons.mp he with rfl | he
    · exact h₁
    rcases List.mem_cons.mp he with rfl | he
    · exact h₂
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    obtain ⟨i, hi, he''⟩ := List.mem_flatMap.mp he'
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he''
    exact h₃ i (List.mem_range.mp hi) k (Nat.lt_succ_iff.mp (List.mem_range.mp hk))

/-! ## Boxes of the factors -/

section Boxes

variable {F : Type*} [Field F] [Algebra ℚ F]

/-- The box of a quotient factor. The rows of `Φ` followed by no rows of `G` are an invertible
matrix times the quotient map of a chart, when `Φ` has full row rank and annihilates `L`. -/
theorem exists_isUnit_stackRows_eq_quotientMap {n p f : ℕ} (Φ : Matrix (Fin f) (Fin n) F)
    (hΦ : f ≤ Φ.rank) (L : Matrix (Fin n) (Fin n) F) (hΦL : Φ * L = 0)
    (G : Matrix (Fin n) (Fin n) F) {A : Matrix (Fin f) (Fin n) ℚ} {B : Matrix (Fin p) (Fin n) ℚ}
    {H : Matrix (Fin f) (Fin p) F} (hAB : LinearIndependent ℚ (fromRows A B).row)
    (hker : ∀ v : Fin n → F, A.map (algebraMap ℚ F) *ᵥ v =
      H *ᵥ (B.map (algebraMap ℚ F) *ᵥ v) → ∃ w, v = L *ᵥ w) :
    ∃ M : Matrix (Fin (f + 0)) (Fin (f + 0)) F, IsUnit M ∧
      stackRows Φ (G.submatrix (Fin.castLE (Nat.zero_le n)) id) = M * quotientMap A B H := by
  refine exists_isUnit_mul_eq (quotientMap A B H) _ (le_rank_quotientMap hAB H) ?_ ?_
  · have := le_rank_stackRows Φ (G.submatrix (Fin.castLE (Nat.zero_le n)) id) L hΦ hΦL
      (Nat.zero_le _)
    simpa using this
  · intro v hv
    rw [stackRows_mulVec, mulVec_eq_zero_of_quotientMap hker Φ hΦL v hv]
    funext r
    refine Fin.addCases (fun r => ?_) (fun t => t.elim0) r
    rw [Fin.append_left]
    rfl

/-- The box of a partial quotient factor. Let `B` be the first `p` rows of `Γ`, with `Γ B L` of
rank `p`. The rows of `Φ` followed by the first `k` rows of `Γ` are an invertible matrix times the
partial quotient with `k` restored directions, when `Φ` has full row rank and annihilates `L`. -/
theorem exists_isUnit_stackRows_eq_partialQuotient {n p f : ℕ} (Φ : Matrix (Fin f) (Fin n) F)
    (hΦ : f ≤ Φ.rank) (L : Matrix (Fin n) (Fin n) F) (hΦL : Φ * L = 0)
    (Γ : Matrix (Fin n) (Fin n) ℚ) (hp : p ≤ n)
    (hΓ : p ≤ ((Γ.map (algebraMap ℚ F)).submatrix (Fin.castLE hp) id * L).rank)
    {A : Matrix (Fin f) (Fin n) ℚ} {H : Matrix (Fin f) (Fin p) F}
    (hAB : LinearIndependent ℚ (fromRows A (Γ.submatrix (Fin.castLE hp) id)).row)
    (hker : ∀ v : Fin n → F, A.map (algebraMap ℚ F) *ᵥ v =
      H *ᵥ ((Γ.submatrix (Fin.castLE hp) id).map (algebraMap ℚ F) *ᵥ v) → ∃ w, v = L *ᵥ w)
    {k : ℕ} (hk : k ≤ p) :
    ∃ M : Matrix (Fin (f + k)) (Fin (f + k)) F, IsUnit M ∧
      stackRows Φ ((Γ.map (algebraMap ℚ F)).submatrix (Fin.castLE (hk.trans hp)) id) =
        M * partialQuotient A (Γ.submatrix (Fin.castLE hp) id) H hk :=
  exists_isUnit_mul_eq _ _ (le_rank_partialQuotient hAB H hk)
    (le_rank_stackRows_submatrix Φ (Γ.map (algebraMap ℚ F)) L hp hk hΦ hΦL hΓ)
    (stackRows_mulVec_eq_zero_of_partialQuotient hp hker Φ hΦL hk)

end Boxes

/-! ## The recurrence of restored images with all seeds -/

/-- The recurrence of restored images with the seeds of quotient boxes bounds the frozen
derivative. Let `L_i` be maps over the algebraic closure `F` of `ℚ(z)`, with the profile
`p = (rank L_0, rank L_1, rank L_2)`. Let `S` be a strip system whose nodes in each mode `i` are
`0, 1, …, p_i`, whose pair bounds for the modes `j < k` are at most the split bounds
`splitImagePair p j k`, and whose seed at every state `w ≤ p` is at most `seedBound p w`. Then the
value of `S` is at most the rank of the frozen derivative of the generic modified core of side `s`
in the directions of all factors. -/
theorem value_le_rank_frozenFull_of_seedBound (s : Fin 2)
    (L : (i : Fin 3) → Matrix (Fin (explicitShape.n i)) (Fin (explicitShape.n i))
      Explicit.GenericField) (S : StripSystem)
    (hnodes : ∀ i, S.nodes i =
      List.range (Profile.get ((L 0).rank, (L 1).rank, (L 2).rank) i + 1))
    (hpair : ∀ j k a b, j < k → k < 3 →
      a ≤ Profile.get ((L 0).rank, (L 1).rank, (L 2).rank) j →
      b ≤ Profile.get ((L 0).rank, (L 1).rank, (L 2).rank) k →
      S.pair j k a b ≤ splitImagePair ((L 0).rank, (L 1).rank, (L 2).rank) j k a b)
    (hseed : ∀ b₀ b₁ b₂, b₀ ≤ (L 0).rank → b₁ ≤ (L 1).rank → b₂ ≤ (L 2).rank →
      S.seed b₀ b₁ b₂ ≤ seedBound ((L 0).rank, (L 1).rank, (L 2).rank) (b₀, b₁, b₂)) :
    S.value ≤
      (frozenFull (Explicit.genericParams.x s) (Explicit.genericParams.x (opp s)) L).rank := by
  classical
  set p : Profile := ((L 0).rank, (L 1).rank, (L 2).rank) with hp
  set x := Explicit.genericParams.x s with hx
  set y := Explicit.genericParams.x (opp s) with hy
  have hrank : ∀ i, (L i).rank ≤ explicitShape.n i := fun i => (L i).rank_le_height
  let f : Fin 3 → ℕ := fun i => explicitShape.n i - (L i).rank
  obtain ⟨Φ, hΦrank, hΦL⟩ : ∃ Φ : (i : Fin 3) → Matrix (Fin (f i)) (Fin (explicitShape.n i))
      Explicit.GenericField, (∀ i, f i ≤ (Φ i).rank) ∧ ∀ i, Φ i * L i = 0 := by
    choose Φ h1 h2 using fun i => exists_left_annihilator (L i)
    exact ⟨Φ, h1, h2⟩
  obtain ⟨Γ, hΓ, hex⟩ := exists_relative_flags_span (k := ℚ)
    (fun j k => imageFamily x y L j k) Φ L (p := fun i => (L i).rank) hrank (fun i => le_rfl)
  let G : (i : Fin 3) → Matrix (Fin (explicitShape.n i)) (Fin (explicitShape.n i))
      Explicit.GenericField := fun i => (Γ i).map (algebraMap ℚ Explicit.GenericField)
  let Z : (i : Fin 3) → Matrix (Fin (f i + explicitShape.n i)) (Fin (explicitShape.n i))
      Explicit.GenericField := fun i => stackRows (Φ i) (G i)
  let W := frozenSpan x y L
  let W' := W.map (transformLin (Z 0) (Z 1) (Z 2))
  let U : ℕ → ℕ → ℕ → ℕ := fun c₀ c₁ c₂ => finrank Explicit.GenericField
    (W'.map (boxMask (initial (f 0 + explicitShape.n 0) (f 0 + c₀))
      (initial (f 1 + explicitShape.n 1) (f 1 + c₁))
      (initial (f 2 + explicitShape.n 2) (f 2 + c₂))))
  let gF : (j k : Fin 3) → ℕ → ℕ → ℕ := fun j k a b =>
    finrank Explicit.GenericField ((Submodule.span Explicit.GenericField (Set.range fun t =>
      Z j * imageFamily x y L j k t * (Z k)ᵀ)).map
        (boxProj (initial (f j + explicitShape.n j) (f j + a))
          (initial (f k + explicitShape.n k) (f k + b))))
  have hsize : ∀ i, S.size i = p.get i + 1 := fun i => by
    rw [StripSystem.size, hnodes, List.length_range]
  have hnode : ∀ i c, c < p.get i + 1 → S.node i c = c := fun i c hc =>
    node_of_nodes S (hnodes i) hc
  have hlen : ∀ i c, c + 1 < p.get i + 1 → S.len i (c + 1) = 1 := fun i c hc =>
    len_of_nodes S (hnodes i) hc
  have hget : ∀ i : Fin 3, p.get i.val = (L i).rank := by
    intro i
    fin_cases i <;> rfl
  have hwidth : ∀ i : Fin 3, width i.val = explicitShape.n i := by
    intro i
    fin_cases i <;> rfl
  have hcorank : ∀ i : Fin 3, corank p i.val = f i := by
    intro i
    fin_cases i <;> rfl
  -- The split pair bounds are at most the gains.
  have hle : ∀ j k : Fin 3, j ≠ k → ∀ a b, a ≤ (L j).rank → b ≤ (L k).rank →
      splitImagePair p j.val k.val a b ≤ gF j k a b := by
    intro j k hjk a b ha hb
    refine max_le ?_ ?_
    · have hRj := le_rank_stackRows_submatrix (Φ j) (G j) (L j) (hrank j) ha (hΦrank j) (hΦL j)
        (hΓ j)
      have hRk := le_rank_stackRows_submatrix (Φ k) (G k) (L k) (hrank k) hb (hΦrank k) (hΦL k)
        (hΓ k)
      have key := ordinary_le_pairRank_stackRows s hjk (Φ j) (Φ k) (Γ j) (Γ k)
        (ha.trans (hrank j)) (hb.trans (hrank k)) hRj hRk
      have e1 : ordinaryImagePair p j.val k.val a b =
          ordinary 53 (explicitShape.n j) (explicitShape.n k) (f j + a) (f k + b)
            (f j * (explicitShape.n j - (f j + a)) + f k * (explicitShape.n k - (f k + b))) := by
        unfold ordinaryImagePair
        rw [hwidth, hwidth, hcorank, hcorank, hget, hget]
        have e2 : explicitShape.n j - (f j + a) = (L j).rank - a := by
          have := hrank j
          simp only [f]
          omega
        have e3 : explicitShape.n k - (f k + b) = (L k).rank - b := by
          have := hrank k
          simp only [f]
          omega
        rw [e2, e3]
        rfl
      rw [e1]
      exact key.trans (pairRank_le_finrank_imageFamily x y L (Z j) (Z k) _ _)
    · have e1 : splitImageTerm p j.val k.val a b =
          ordinary 53 (explicitShape.n j) (explicitShape.n k) (f j) (f k)
              (f j * (explicitShape.n j - f j) + f k * (explicitShape.n k - f k)) +
            max (ordinary 53 (explicitShape.n j) (explicitShape.n k) a (f k)
                (a * (explicitShape.n j - a) + f k * (explicitShape.n k - f k)))
              (ordinary 53 (explicitShape.n k) (explicitShape.n j) b (f j)
                (b * (explicitShape.n k - b) + f j * (explicitShape.n j - f j))) := by
        unfold splitImageTerm
        rw [hwidth, hwidth, hcorank, hcorank]
        rfl
      rw [e1]
      exact splitImageTerm_le_finrank s L Φ G hΦrank hΦL hΓ hjk ha hb
  -- The closed tables stay below the gains.
  have htable : ∀ j k : Fin 3, j ≠ k → ∀ t : ℕ → ℕ → ℕ,
      (∀ a < (L j).rank + 1, ∀ b < (L k).rank + 1, t a b ≤ splitImagePair p j.val k.val a b) →
      ∀ a < (L j).rank + 1, ∀ b < (L k).rank + 1,
        closeTable ((L j).rank + 1) ((L k).rank + 1) t a b ≤ gF j k a b := by
    intro j k hjk t ht
    refine closeTable_le_finrank_boxProj _ (hrank j) (hrank k) (fun I J => hex j k hjk I J) t ?_
    intro a ha b hb
    exact (ht a ha b hb).trans (hle j k hjk a b (Nat.lt_succ_iff.mp ha) (Nat.lt_succ_iff.mp hb))
  -- The quotient charts of the maps, from the first `p_i` rows of the flags.
  have hch : ∀ i, ∃ (A : Matrix (Fin (explicitShape.n i - (L i).rank)) (Fin (explicitShape.n i)) ℚ)
      (H : Matrix (Fin (explicitShape.n i - (L i).rank)) (Fin (L i).rank) Explicit.GenericField),
      LinearIndependent ℚ (fromRows A ((Γ i).submatrix (Fin.castLE (hrank i)) id)).row ∧
      A.map (algebraMap ℚ Explicit.GenericField) * L i =
        H * (((Γ i).submatrix (Fin.castLE (hrank i)) id).map
          (algebraMap ℚ Explicit.GenericField) * L i) ∧
      ∀ v : Fin (explicitShape.n i) → Explicit.GenericField,
        A.map (algebraMap ℚ Explicit.GenericField) *ᵥ v =
          H *ᵥ (((Γ i).submatrix (Fin.castLE (hrank i)) id).map
            (algebraMap ℚ Explicit.GenericField) *ᵥ v) → ∃ w, v = L i *ᵥ w :=
    fun i => exists_quotientChart (L i) _ rfl (hΓ i)
  choose A H hAB hAL hker using hch
  let C : Charts L := ⟨A, fun i => (Γ i).submatrix (Fin.castLE (hrank i)) id, H, hAB, hAL, hker⟩
  have hsurj : ∀ {m N : ℕ} (P : Matrix (Fin m) (Fin N) Explicit.GenericField), m ≤ P.rank →
      Function.Surjective P.mulVec := fun P hP => by
    rw [Matrix.mulVec_surjective_iff_rank_eq_card, Fintype.card_fin]
    exact le_antisymm P.rank_le_height hP
  -- The boxes of the quotient factors and of the partial quotient factors.
  have hQbox : ∀ i, ∃ M : Matrix (Fin (f i + 0)) (Fin (f i + 0)) Explicit.GenericField, IsUnit M ∧
      stackRows (Φ i) ((G i).submatrix (Fin.castLE (Nat.zero_le _)) id) =
        M * quotientMap (C.A i) (C.B i) (C.H i) := fun i =>
    exists_isUnit_stackRows_eq_quotientMap (Φ i) (hΦrank i) (L i) (hΦL i) (G i) (C.indep i)
      (C.ker i)
  have hPbox : ∀ i {k : ℕ} (hk : k ≤ (L i).rank), ∃ M : Matrix (Fin (f i + k)) (Fin (f i + k))
      Explicit.GenericField, IsUnit M ∧
      stackRows (Φ i) ((G i).submatrix (Fin.castLE (hk.trans (hrank i))) id) =
        M * partialQuotient (C.A i) (C.B i) (C.H i) hk := fun i k hk =>
    exists_isUnit_stackRows_eq_partialQuotient (Φ i) (hΦrank i) (L i) (hΦL i) (Γ i) (hrank i)
      (hΓ i) (C.indep i) (C.ker i) hk
  have hΨL : ∀ i, quotientMap (C.A i) (C.B i) (C.H i) * L i = 0 := fun i =>
    quotientMap_mul_eq_zero (C.mul_eq i)
  have hQs : ∀ i, Function.Surjective (quotientMap (C.A i) (C.B i) (C.H i)).mulVec := fun i =>
    hsurj _ (le_rank_quotientMap (C.indep i) (C.H i))
  have hPs : ∀ i {k : ℕ} (hk : k ≤ (L i).rank),
      Function.Surjective (partialQuotient (C.A i) (C.B i) (C.H i) hk).mulVec := fun i k hk =>
    hsurj _ (le_rank_partialQuotient (C.indep i) (C.H i) hk)
  -- The seeds.
  have htan : tangentSeed p ≤ U 0 0 0 := by
    have key := tangentSeed_le_finrank_map_boxMask s L Φ G hΦrank hΦL
    have e : tangentSeed p = 1851 + f 0 * f 1 * f 2 - 12 * 12 * 13 := rfl
    rw [e]
    simpa only [U, W', W, Z, Nat.add_zero] using key
  have hbot : bottom 2200 2116 p (stripWidths p none) none 0 ≤ U 0 0 0 := by
    obtain ⟨M₀, hM₀, h₀⟩ := hQbox 0
    obtain ⟨M₁, hM₁, h₁⟩ := hQbox 1
    obtain ⟨M₂, hM₂, h₂⟩ := hQbox 2
    refine (bottom_none_le_finrank_cpTangent s L C).trans
      ((Submodule.finrank_mono (cpTangent_le_map_frozenSpan x y L _ _ _ (hQs 0) (hQs 1) (hQs 2)
        (Or.inl (hΨL 0)) (Or.inl (hΨL 0)) (Or.inl (hΨL 1)))).trans ?_)
    exact finrank_map_transformLin_le_box W (Φ 0) (Φ 1) (Φ 2) (G 0) (G 1) (G 2) _ _ _ _ _ _
      M₀ M₁ M₂ hM₀ hM₁ hM₂ h₀ h₁ h₂
  have hstart : ∀ i < 3, ∀ k ≤ p.get i, bottom 2200 2116 (modeStart p i k).caps
      (modeStart p i k).widths (some i) (modeStart p i k).source ≤
        U (modeStart p i k).state.1 (modeStart p i k).state.2.1 (modeStart p i k).state.2.2 := by
    intro i hi k hk
    interval_cases i
    · obtain ⟨M₀, hM₀, h₀⟩ := hPbox 0 hk
      obtain ⟨M₁, hM₁, h₁⟩ := hQbox 1
      obtain ⟨M₂, hM₂, h₂⟩ := hQbox 2
      refine (bottom_modeStart_zero_le s L C hk).trans
        ((Submodule.finrank_mono (cpTangent_le_map_frozenSpan x y L _ _ _ (hPs 0 hk) (hQs 1)
          (hQs 2) (Or.inr (hΨL 1)) (Or.inr (hΨL 2)) (Or.inl (hΨL 1)))).trans ?_)
      exact finrank_map_transformLin_le_box W (Φ 0) (Φ 1) (Φ 2) (G 0) (G 1) (G 2) _ _ _ _ _ _
        M₀ M₁ M₂ hM₀ hM₁ hM₂ h₀ h₁ h₂
    · obtain ⟨M₀, hM₀, h₀⟩ := hQbox 0
      obtain ⟨M₁, hM₁, h₁⟩ := hPbox 1 hk
      obtain ⟨M₂, hM₂, h₂⟩ := hQbox 2
      refine (bottom_modeStart_one_le s L C hk).trans
        ((Submodule.finrank_mono (cpTangent_le_map_frozenSpan x y L _ _ _ (hQs 0) (hPs 1 hk)
          (hQs 2) (Or.inl (hΨL 0)) (Or.inl (hΨL 0)) (Or.inr (hΨL 2)))).trans ?_)
      exact finrank_map_transformLin_le_box W (Φ 0) (Φ 1) (Φ 2) (G 0) (G 1) (G 2) _ _ _ _ _ _
        M₀ M₁ M₂ hM₀ hM₁ hM₂ h₀ h₁ h₂
    · obtain ⟨M₀, hM₀, h₀⟩ := hQbox 0
      obtain ⟨M₁, hM₁, h₁⟩ := hQbox 1
      obtain ⟨M₂, hM₂, h₂⟩ := hPbox 2 hk
      refine (bottom_modeStart_two_le s L C hk).trans
        ((Submodule.finrank_mono (cpTangent_le_map_frozenSpan x y L _ _ _ (hQs 0) (hQs 1)
          (hPs 2 hk) (Or.inl (hΨL 0)) (Or.inl (hΨL 0)) (Or.inl (hΨL 1)))).trans ?_)
      exact finrank_map_transformLin_le_box W (Φ 0) (Φ 1) (Φ 2) (G 0) (G 1) (G 2) _ _ _ _ _ _
        M₀ M₁ M₂ hM₀ hM₁ hM₂ h₀ h₁ h₂
  have hseed' : ∀ c₀ c₁ c₂, c₀ < S.size 0 → c₁ < S.size 1 → c₂ < S.size 2 →
      S.seed (S.node 0 c₀) (S.node 1 c₁) (S.node 2 c₂) ≤ U c₀ c₁ c₂ := by
    intro c₀ c₁ c₂ h₀ h₁ h₂
    rw [hsize] at h₀ h₁ h₂
    rw [hnode 0 c₀ h₀, hnode 1 c₁ h₁, hnode 2 c₂ h₂]
    refine (hseed c₀ c₁ c₂ (Nat.lt_succ_iff.mp h₀) (Nat.lt_succ_iff.mp h₁)
      (Nat.lt_succ_iff.mp h₂)).trans ?_
    exact seedBound_le (M := fun c => U c.1 c.2.1 c.2.2) htan hbot hstart (c₀, c₁, c₂)
  -- The steps.
  have hgF : ∀ j k a b, gF j k a b = finrank Explicit.GenericField
      (Submodule.span Explicit.GenericField (Set.range fun t =>
        boxProj (initial (f j + explicitShape.n j) (f j + a))
          (initial (f k + explicitShape.n k) (f k + b))
          (Z j * imageFamily x y L j k t * (Z k)ᵀ))) := by
    intro j k a b
    show finrank Explicit.GenericField ((Submodule.span Explicit.GenericField (Set.range fun t =>
      Z j * imageFamily x y L j k t * (Z k)ᵀ)).map
        (boxProj (initial (f j + explicitShape.n j) (f j + a))
          (initial (f k + explicitShape.n k) (f k + b)))) = _
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  have hkillZ : ∀ i (v : Fin (explicitShape.n i) → Explicit.GenericField),
      Φ i *ᵥ (L i *ᵥ v) = 0 := fun i v => by
    rw [Matrix.mulVec_mulVec, hΦL, Matrix.zero_mulVec]
  have hstep₀ : ∀ c₀ c₁ c₂, c₀ + 1 < S.size 0 → c₁ < S.size 1 → c₂ < S.size 2 →
      U c₀ c₁ c₂ + S.len 0 (c₀ + 1) * S.table 0 c₁ c₂ ≤ U (c₀ + 1) c₁ c₂ := by
    intro c₀ c₁ c₂ h₀ h₁ h₂
    rw [hsize] at h₀ h₁ h₂
    rw [hlen 0 c₀ h₀, one_mul]
    have htab : S.table 0 c₁ c₂ ≤ gF 1 2 c₁ c₂ := by
      have := htable 1 2 (by decide) (S.base 0) (fun a ha b hb => by
        show S.pair (otherFst 0) (otherSnd 0) (S.node (otherFst 0) a) (S.node (otherSnd 0) b) ≤ _
        rw [show otherFst 0 = 1 from rfl, show otherSnd 0 = 2 from rfl, hnode 1 a ha,
          hnode 2 b hb]
        exact hpair 1 2 a b (by decide) (by decide) (Nat.lt_succ_iff.mp ha)
          (Nat.lt_succ_iff.mp hb)) c₁ h₁ c₂ h₂
      simp only [StripSystem.table, otherFst, otherSnd, hsize]
      exact this
    refine (Nat.add_le_add_left htab _).trans ?_
    have hc₀ : c₀ < (L 0).rank := by
      have := hget 0
      simp only [Fin.val_zero] at this
      omega
    obtain ⟨v, hv⟩ := exists_mask_stackRows_eq_single (Φ 0) (G 0) (L 0) (hrank 0) (hΦL 0) (hΓ 0)
      hc₀
    have hlt : f 0 + c₀ < f 0 + explicitShape.n 0 := by
      have := hrank 0
      omega
    have hv' : mask (insert ⟨f 0 + c₀, hlt⟩ (initial (f 0 + explicitShape.n 0) (f 0 + c₀)))
        (Z 0 *ᵥ (L 0 *ᵥ v)) = Pi.single ⟨f 0 + c₀, hlt⟩ 1 := by
      rw [insert_initial hlt, show f 0 + c₀ + 1 = f 0 + (c₀ + 1) by omega]
      exact hv
    have key := finrank_map_boxMask_add_le_span₀ W'
      (fun t => boxProj (initial (f 1 + explicitShape.n 1) (f 1 + c₁))
        (initial (f 2 + explicitShape.n 2) (f 2 + c₂)) (Z 1 * imageFamily x y L 1 2 t * (Z 2)ᵀ))
      (initial (f 1 + explicitShape.n 1) (f 1 + c₁)) (initial (f 2 + explicitShape.n 2) (f 2 + c₂))
      (notMem_initial hlt) (fun t => by
        rcases t with h | h
        · refine ⟨transformLin (Z 0) (Z 1) (Z 2) (Tensor.pure (L 0 *ᵥ v) (x 1 h) (x 2 h)),
            Submodule.mem_map_of_mem (pure_mulVec_mem_frozenSpan₀ x y L h v), ?_⟩
          rw [transformLin_apply, Tensor.transform_pure, boxMask_pure, hv', pure_single_left]
          simp only [imageFamily, mul_vecMulVec_mul_transpose, boxProj_vecMulVec]
        · refine ⟨transformLin (Z 0) (Z 1) (Z 2)
            (Tensor.pure (L 0 *ᵥ v) (L 1 *ᵥ y 1 h) (x 2 h) +
              Tensor.pure (L 0 *ᵥ v) (x 1 h) (L 2 *ᵥ y 2 h)), Submodule.mem_map_of_mem ?_, ?_⟩
          · have h1 := pure_add_mem_frozenSpan₀ x y L h (L 0 *ᵥ v)
            have h2 := pure_mulVec_mem_frozenSpan₀ x y L h v
            have := sub_mem h1 h2
            rwa [add_assoc, add_sub_cancel_left] at this
          · rw [map_add, transformLin_apply, transformLin_apply, Tensor.transform_pure,
              Tensor.transform_pure, map_add, boxMask_pure, boxMask_pure, hv', pure_single_left,
              pure_single_left]
            funext i j o
            simp only [imageFamily, Matrix.mul_add, Matrix.add_mul, map_add,
              mul_vecMulVec_mul_transpose, boxProj_vecMulVec, Pi.add_apply, Matrix.add_apply]
            split_ifs <;> simp)
    rw [insert_initial hlt, show f 0 + c₀ + 1 = f 0 + (c₀ + 1) by omega, ← hgF] at key
    exact key
  have hstep₁ : ∀ c₀ c₁ c₂, c₀ < S.size 0 → c₁ + 1 < S.size 1 → c₂ < S.size 2 →
      U c₀ c₁ c₂ + S.len 1 (c₁ + 1) * S.table 1 c₀ c₂ ≤ U c₀ (c₁ + 1) c₂ := by
    intro c₀ c₁ c₂ h₀ h₁ h₂
    rw [hsize] at h₀ h₁ h₂
    rw [hlen 1 c₁ h₁, one_mul]
    have htab : S.table 1 c₀ c₂ ≤ gF 0 2 c₀ c₂ := by
      have := htable 0 2 (by decide) (S.base 1) (fun a ha b hb => by
        show S.pair (otherFst 1) (otherSnd 1) (S.node (otherFst 1) a) (S.node (otherSnd 1) b) ≤ _
        rw [show otherFst 1 = 0 from rfl, show otherSnd 1 = 2 from rfl, hnode 0 a ha,
          hnode 2 b hb]
        exact hpair 0 2 a b (by decide) (by decide) (Nat.lt_succ_iff.mp ha)
          (Nat.lt_succ_iff.mp hb)) c₀ h₀ c₂ h₂
      simp only [StripSystem.table, otherFst, otherSnd, hsize]
      exact this
    refine (Nat.add_le_add_left htab _).trans ?_
    have hc₁ : c₁ < (L 1).rank := by
      have := hget 1
      simp only [Fin.val_one] at this
      omega
    obtain ⟨v, hv⟩ := exists_mask_stackRows_eq_single (Φ 1) (G 1) (L 1) (hrank 1) (hΦL 1) (hΓ 1)
      hc₁
    have hlt : f 1 + c₁ < f 1 + explicitShape.n 1 := by
      have := hrank 1
      omega
    have hv' : mask (insert ⟨f 1 + c₁, hlt⟩ (initial (f 1 + explicitShape.n 1) (f 1 + c₁)))
        (Z 1 *ᵥ (L 1 *ᵥ v)) = Pi.single ⟨f 1 + c₁, hlt⟩ 1 := by
      rw [insert_initial hlt, show f 1 + c₁ + 1 = f 1 + (c₁ + 1) by omega]
      exact hv
    have key := finrank_map_boxMask_add_le_span₁ W'
      (fun t => boxProj (initial (f 0 + explicitShape.n 0) (f 0 + c₀))
        (initial (f 2 + explicitShape.n 2) (f 2 + c₂)) (Z 0 * imageFamily x y L 0 2 t * (Z 2)ᵀ))
      (initial (f 0 + explicitShape.n 0) (f 0 + c₀)) (initial (f 2 + explicitShape.n 2) (f 2 + c₂))
      (notMem_initial hlt) (fun t => by
        rcases t with h | h
        · refine ⟨transformLin (Z 0) (Z 1) (Z 2) (Tensor.pure (x 0 h) (L 1 *ᵥ v) (x 2 h)),
            Submodule.mem_map_of_mem (pure_mulVec_mem_frozenSpan₁ x y L h v), ?_⟩
          rw [transformLin_apply, Tensor.transform_pure, boxMask_pure, hv', pure_single_mid]
          simp only [imageFamily, mul_vecMulVec_mul_transpose, boxProj_vecMulVec]
        · refine ⟨transformLin (Z 0) (Z 1) (Z 2)
            (Tensor.pure (L 0 *ᵥ y 0 h) (L 1 *ᵥ v) (x 2 h) +
              Tensor.pure (x 0 h) (L 1 *ᵥ v) (L 2 *ᵥ y 2 h)), Submodule.mem_map_of_mem ?_, ?_⟩
          · have h1 := pure_add_mem_frozenSpan₁ x y L h (L 1 *ᵥ v)
            have h2 := pure_mulVec_mem_frozenSpan₁ x y L h v
            have := sub_mem h1 h2
            rwa [add_assoc, add_sub_cancel_left] at this
          · rw [map_add, transformLin_apply, transformLin_apply, Tensor.transform_pure,
              Tensor.transform_pure, map_add, boxMask_pure, boxMask_pure, hv', pure_single_mid,
              pure_single_mid]
            funext i j o
            simp only [imageFamily, Matrix.mul_add, Matrix.add_mul, map_add,
              mul_vecMulVec_mul_transpose, boxProj_vecMulVec, Pi.add_apply, Matrix.add_apply]
            split_ifs <;> simp)
    rw [insert_initial hlt, show f 1 + c₁ + 1 = f 1 + (c₁ + 1) by omega, ← hgF] at key
    exact key
  have hstep₂ : ∀ c₀ c₁ c₂, c₀ < S.size 0 → c₁ < S.size 1 → c₂ + 1 < S.size 2 →
      U c₀ c₁ c₂ + S.len 2 (c₂ + 1) * S.table 2 c₀ c₁ ≤ U c₀ c₁ (c₂ + 1) := by
    intro c₀ c₁ c₂ h₀ h₁ h₂
    rw [hsize] at h₀ h₁ h₂
    rw [hlen 2 c₂ h₂, one_mul]
    have htab : S.table 2 c₀ c₁ ≤ gF 0 1 c₀ c₁ := by
      have := htable 0 1 (by decide) (S.base 2) (fun a ha b hb => by
        show S.pair (otherFst 2) (otherSnd 2) (S.node (otherFst 2) a) (S.node (otherSnd 2) b) ≤ _
        rw [show otherFst 2 = 0 from rfl, show otherSnd 2 = 1 from rfl, hnode 0 a ha,
          hnode 1 b hb]
        exact hpair 0 1 a b (by decide) (by decide) (Nat.lt_succ_iff.mp ha)
          (Nat.lt_succ_iff.mp hb)) c₀ h₀ c₁ h₁
      simp only [StripSystem.table, otherFst, otherSnd, hsize]
      exact this
    refine (Nat.add_le_add_left htab _).trans ?_
    have hc₂ : c₂ < (L 2).rank := by
      have := hget 2
      simp only [Fin.val_two] at this
      omega
    obtain ⟨v, hv⟩ := exists_mask_stackRows_eq_single (Φ 2) (G 2) (L 2) (hrank 2) (hΦL 2) (hΓ 2)
      hc₂
    have hlt : f 2 + c₂ < f 2 + explicitShape.n 2 := by
      have := hrank 2
      omega
    have hv' : mask (insert ⟨f 2 + c₂, hlt⟩ (initial (f 2 + explicitShape.n 2) (f 2 + c₂)))
        (Z 2 *ᵥ (L 2 *ᵥ v)) = Pi.single ⟨f 2 + c₂, hlt⟩ 1 := by
      rw [insert_initial hlt, show f 2 + c₂ + 1 = f 2 + (c₂ + 1) by omega]
      exact hv
    have key := finrank_map_boxMask_add_le_span₂ W'
      (fun t => boxProj (initial (f 0 + explicitShape.n 0) (f 0 + c₀))
        (initial (f 1 + explicitShape.n 1) (f 1 + c₁)) (Z 0 * imageFamily x y L 0 1 t * (Z 1)ᵀ))
      (initial (f 0 + explicitShape.n 0) (f 0 + c₀)) (initial (f 1 + explicitShape.n 1) (f 1 + c₁))
      (notMem_initial hlt) (fun t => by
        rcases t with h | h
        · refine ⟨transformLin (Z 0) (Z 1) (Z 2) (Tensor.pure (x 0 h) (x 1 h) (L 2 *ᵥ v)),
            Submodule.mem_map_of_mem (pure_mulVec_mem_frozenSpan₂ x y L h v), ?_⟩
          rw [transformLin_apply, Tensor.transform_pure, boxMask_pure, hv', pure_single_right]
          simp only [imageFamily, mul_vecMulVec_mul_transpose, boxProj_vecMulVec]
        · refine ⟨transformLin (Z 0) (Z 1) (Z 2)
            (Tensor.pure (L 0 *ᵥ y 0 h) (x 1 h) (L 2 *ᵥ v) +
              Tensor.pure (x 0 h) (L 1 *ᵥ y 1 h) (L 2 *ᵥ v)), Submodule.mem_map_of_mem ?_, ?_⟩
          · have h1 := pure_add_mem_frozenSpan₂ x y L h (L 2 *ᵥ v)
            have h2 := pure_mulVec_mem_frozenSpan₂ x y L h v
            have := sub_mem h1 h2
            rwa [add_assoc, add_sub_cancel_left] at this
          · rw [map_add, transformLin_apply, transformLin_apply, Tensor.transform_pure,
              Tensor.transform_pure, map_add, boxMask_pure, boxMask_pure, hv', pure_single_right,
              pure_single_right]
            funext i j o
            simp only [imageFamily, Matrix.mul_add, Matrix.add_mul, map_add,
              mul_vecMulVec_mul_transpose, boxProj_vecMulVec, Pi.add_apply, Matrix.add_apply]
            split_ifs <;> simp)
    rw [insert_initial hlt, show f 2 + c₂ + 1 = f 2 + (c₂ + 1) by omega, ← hgF] at key
    exact key
  have hval := S.value_le_of U (by rw [hsize]; omega) (by rw [hsize]; omega)
    (by rw [hsize]; omega) hseed' hstep₀ hstep₁ hstep₂
  rw [hsize, hsize, hsize, Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_cancel] at hval
  refine hval.trans ?_
  calc U (p.get 0) (p.get 1) (p.get 2) ≤ finrank Explicit.GenericField W' :=
        Submodule.finrank_map_le _ _
    _ ≤ finrank Explicit.GenericField W := Submodule.finrank_map_le _ _
    _ = _ := (rank_frozenFull_eq x y L).symm


/-! ## Comparison with the seeds of the profile checks -/

/-- An entry of the seed bound at its state is at most the seed bound there. -/
theorem le_seedBound_of_mem {p w : Profile} {v : ℕ}
    (h : (w, v) ∈ ((((0, 0, 0) : Profile), tangentSeed p) ::
      (((0, 0, 0) : Profile), bottom 2200 2116 p (stripWidths p none) none 0) ::
        (allStarts p).map fun e =>
          (e.state, bottom 2200 2116 e.caps e.widths (some e.mode) e.source))) :
    v ≤ seedBound p w := by
  unfold seedBound
  refine le_maxList_of_mem (List.mem_filterMap.2 ⟨(w, v), h, ?_⟩)
  simp

/-- Every extra start of the profile checks is a start of some mode. -/
theorem mem_allStarts_of_mem_extraSeeds {p : Profile} {e : ExtraSeed} (he : e ∈ extraSeeds p) :
    e ∈ allStarts p := by
  unfold extraSeeds at he
  obtain ⟨o, ho, he⟩ := List.mem_flatMap.mp he
  have hi : o.1 < 3 := by
    simp only [orders, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  dsimp only at he
  by_cases hc : o.2.2 < o.2.1 ∨ 2 < corank p o.1 ∨ corank p o.2.1 = 0 ∨ corank p o.2.2 = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at he
    simp at he
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at he
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    have hk' : k ≤ p.get o.1 := by
      by_cases hf : corank p o.1 ≠ 0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hf), List.mem_range'_1] at hk
        omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hf)] at hk
        exact Nat.lt_succ_iff.mp (List.mem_range.mp hk)
    exact List.mem_flatMap.mpr ⟨o.1, List.mem_range.mpr hi,
      List.mem_map.mpr ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hk'), rfl⟩⟩

/-- The seeds of the recurrence of restored images of the profile checks, without a retained mode
and with the Jacobian bounds `1851`, `2200` and `2116`, are at most the seed bound. -/
theorem imageSeed_le_seedBound (p w : Profile) :
    imageSeed 2200 2116 p none (stripInside 1851 2200 2116 p none) w ≤ seedBound p w := by
  unfold imageSeed
  refine maxList_le fun v hv => ?_
  obtain ⟨e, he, hev⟩ := List.mem_filterMap.mp hv
  split_ifs at hev with hw
  cases hev
  subst hw
  rcases List.mem_cons.mp he with rfl | he
  · have hinit : (mk3 fun i => if (none : Option ℕ) = some i then p.get i else 0) =
        ((0, 0, 0) : Profile) := by simp [mk3]
    have hinside : stripInside 1851 2200 2116 p none =
        max (bottom 2200 2116 p (stripWidths p none) none 0) (tangentSeed p) := by
      simp [stripInside, stripSource, tangentSeed]
    simp only [hinit, hinside]
    exact max_le (le_seedBound_of_mem (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (le_seedBound_of_mem (List.mem_cons_self ..))
  · simp only [ite_true, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    exact le_seedBound_of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨e', mem_allStarts_of_mem_extraSeeds he', rfl⟩)))

/-- The recurrence of restored images with split pair bounds and the seeds of the profile checks
bounds the frozen derivative. Let `L_i` be maps over the algebraic closure `F` of `ℚ(z)` with
profile `p`. Then the strip system with the nodes `0, 1, …, p_i`, the split pair bounds and the
seeds `imageSeed` of the profile checks without a retained mode, started from the inside bound,
has value at most the rank of the frozen derivative of the generic modified core of side `s` in
the directions of all factors. -/
theorem value_splitImageSeeds_le_rank_frozenFull (s : Fin 2)
    (L : (i : Fin 3) → Matrix (Fin (explicitShape.n i)) (Fin (explicitShape.n i))
      Explicit.GenericField) :
    ({ nodes := fun i => List.range (Profile.get ((L 0).rank, (L 1).rank, (L 2).rank) i + 1)
       pair := splitImagePair ((L 0).rank, (L 1).rank, (L 2).rank)
       seed := fun b₀ b₁ b₂ => imageSeed 2200 2116 ((L 0).rank, (L 1).rank, (L 2).rank) none
        (stripInside 1851 2200 2116 ((L 0).rank, (L 1).rank, (L 2).rank) none) (b₀, b₁, b₂) } :
        StripSystem).value ≤
      (frozenFull (Explicit.genericParams.x s) (Explicit.genericParams.x (opp s)) L).rank :=
  value_le_rank_frozenFull_of_seedBound s L _ (fun _ => rfl) (fun _ _ _ _ _ _ _ _ => le_rfl)
    (fun _ _ _ _ _ _ => imageSeed_le_seedBound _ _)

end OpenTanuki.Additivity.ExplicitPair.StripBound

