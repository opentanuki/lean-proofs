import OpenTanuki.Additivity.ExplicitPair.StripBounds.SeededRecurrence
import OpenTanuki.Additivity.ExplicitPair.StripBounds.PairedImageTerm
import OpenTanuki.Additivity.ExplicitPair.StripBounds.CombinedImageCheck

/-!
# Strip bounds: the recurrence of restored images with pair bounds below the gains

Fix a side `s` and maps `L_i` over the algebraic closure `F` of `ℚ(z)`, with profile
`p = (rank L_0, rank L_1, rank L_2)` and coranks `f_i = n_i - p_i`, where `n = (12, 12, 13)`.
Write `x_{ih}` for the generic core factors of side `s` and `y_{ih}` for those of the opposite side.
The recurrence of restored images (`StripBounds/ImageRecurrence.lean`) bounds the rank of the frozen
derivative of the generic modified core in the directions of all factors from below. This module
proves this bound for every pair bound that stays below the gains of the steps, with the seeds of
`StripBounds/SeededRecurrence.lean`.

**Gains.** Choose `f_i × n_i` matrices `Φ_i` of full row rank with `Φ_i L_i = 0`, and square
matrices `Γ_i` over `ℚ` whose first `p_i` rows times `L_i` have rank `p_i`, and write
`Z_i = (Φ_i; Γ_i)` for the stacked matrices. The step of the recurrence for the modes `j ≠ k` at `a`
and `b` restored image directions gains the dimension of the projection of the span of the matrices
`Z_j A Z_kᵀ`, for the pair products and shifted sums `A` of `imageFamily`, to the first `f_j + a`
rows and the first `f_k + b` columns. A pair bound `B` stays below the gains
(`PairBoundBelowGains B`) if `B p j k a b` is at most this dimension for all such `Φ_i` and `Γ_i`
whose entries of `Φ_i` generate a field of transcendence degree at most `f_i p_i` over `ℚ`.

* The larger of two pair bounds below the gains stays below the gains
  (`PairBoundBelowGains.max`), and so does every smaller pair bound
  (`PairBoundBelowGains.of_le`).
* The split bounds `splitImagePair` stay below the gains (`splitImagePair_belowGains`), and so do
  the two-block bounds `pairedImageTerm` (`pairedImageTerm_belowGains`). Hence so does their
  maximum, the combined pair bound `combinedPair` of `StripBounds/CombinedImageCheck.lean`
  (`combinedPair_belowGains`).

**Recurrence.** A strip system whose nodes are `0, 1, …, p_i`, whose pair bounds are at most a pair
bound below the gains, and whose seed at every state `w ≤ p` is at most `seedBound p w`, has value
at most the rank of the frozen derivative (`value_le_rank_frozenFull_of_belowGains`). The proof is
that of `value_le_rank_frozenFull_of_seedBound`, with the annihilators `Φ_i` taken in pivot charts
so that their entries have transcendence degree at most `f_i p_i`.

**Certificates.** The recurrence `seededImageSystem pair p` has the pair bounds `pair p` and the
seed bound as seeds. An accepted certificate of `checkSeededImage pair` proves that its value
exceeds `26 (37 - 2) + D(p)` (`checkSeededImage_sound`). If `pair` stays below the gains, then the
frozen derivative of the generic modified core of either side, for maps of the profile of the
certificate, has rank greater than `26 (37 - 2) + D(p)`
(`threshold_lt_rank_frozenFull_of_checkSeededImage`).

A further pair bound `B'` with a proof of `PairBoundBelowGains B'` enters the recurrence as the
maximum `fun p i j a b => max (combinedPair p i j a b) (B' p i j a b)`, which stays below the gains
by `PairBoundBelowGains.max`, with certificates of `checkSeededImage` for that maximum.
-/

namespace OpenTanuki.Additivity.ExplicitPair.StripBound

open Matrix Module OpenTanuki OpenTanuki.Additivity.ExplicitPair.ProfileCheck

/-! ## Pair bounds below the gains -/

/-- A pair bound below the gains of the recurrence of restored images. For every side `s` and maps
`L_i` over the algebraic closure `F` of `ℚ(z)` with profile `p = (rank L_0, rank L_1, rank L_2)` and
coranks `f_i = n_i - p_i`, for every family of `f_i × n_i` matrices `Φ_i` of full row rank with
`Φ_i L_i = 0` whose entries generate a field of transcendence degree at most `f_i p_i` over `ℚ`, and
for every family of square matrices `Γ_i` over `ℚ` whose first `p_i` rows times `L_i` have rank
`p_i`, the bound `B p j k a b` for two modes `j ≠ k` with `a ≤ p_j` and `b ≤ p_k` is at most the
dimension of the projection of the span of the matrices `Z_j A Z_kᵀ`, with `Z_i = (Φ_i; Γ_i)` and
`A` running over `imageFamily`, to the first `f_j + a` rows and the first `f_k + b` columns. -/
def PairBoundBelowGains (B : Profile → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (s : Fin 2)
    (L : (i : Fin 3) → Matrix (Fin (explicitShape.n i)) (Fin (explicitShape.n i))
      Explicit.GenericField)
    (Φ : (i : Fin 3) → Matrix (Fin (explicitShape.n i - (L i).rank)) (Fin (explicitShape.n i))
      Explicit.GenericField)
    (Γ : (i : Fin 3) → Matrix (Fin (explicitShape.n i)) (Fin (explicitShape.n i)) ℚ),
    (∀ i, explicitShape.n i - (L i).rank ≤ (Φ i).rank) → (∀ i, Φ i * L i = 0) →
    (∀ i, Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range fun c :
      Fin (explicitShape.n i - (L i).rank) × Fin (explicitShape.n i) => Φ i c.1 c.2)) ≤
        ((explicitShape.n i - (L i).rank) * (explicitShape.n i -
          (explicitShape.n i - (L i).rank)) : ℕ)) →
    (∀ i, (L i).rank ≤ (((Γ i).map (algebraMap ℚ Explicit.GenericField)).submatrix
      (Fin.castLE (L i).rank_le_height) id * L i).rank) →
    ∀ j k : Fin 3, j ≠ k → ∀ a b, a ≤ (L j).rank → b ≤ (L k).rank →
      B ((L 0).rank, (L 1).rank, (L 2).rank) j.val k.val a b ≤
        finrank Explicit.GenericField ((Submodule.span Explicit.GenericField (Set.range fun t =>
          stackRows (Φ j) ((Γ j).map (algebraMap ℚ Explicit.GenericField)) *
            imageFamily (Explicit.genericParams.x s) (Explicit.genericParams.x (opp s)) L j k t *
              (stackRows (Φ k) ((Γ k).map (algebraMap ℚ Explicit.GenericField)))ᵀ)).map
          (boxProj (initial (explicitShape.n j - (L j).rank + explicitShape.n j)
            (explicitShape.n j - (L j).rank + a))
            (initial (explicitShape.n k - (L k).rank + explicitShape.n k)
              (explicitShape.n k - (L k).rank + b))))

/-- The larger of two pair bounds below the gains stays below the gains. -/
theorem PairBoundBelowGains.max {B₁ B₂ : Profile → ℕ → ℕ → ℕ → ℕ → ℕ}
    (h₁ : PairBoundBelowGains B₁) (h₂ : PairBoundBelowGains B₂) :
    PairBoundBelowGains fun p i j a b => max (B₁ p i j a b) (B₂ p i j a b) :=
  fun s L Φ Γ hΦrank hΦL hΦ0 hΓ j k hjk a b ha hb =>
    max_le (h₁ s L Φ Γ hΦrank hΦL hΦ0 hΓ j k hjk a b ha hb)
      (h₂ s L Φ Γ hΦrank hΦL hΦ0 hΓ j k hjk a b ha hb)

/-- A pair bound at most a pair bound below the gains stays below the gains. -/
theorem PairBoundBelowGains.of_le {B B' : Profile → ℕ → ℕ → ℕ → ℕ → ℕ}
    (h : PairBoundBelowGains B') (hle : ∀ p i j a b, B p i j a b ≤ B' p i j a b) :
    PairBoundBelowGains B :=
  fun s L Φ Γ hΦrank hΦL hΦ0 hΓ j k hjk a b ha hb =>
    (hle _ _ _ _ _).trans (h s L Φ Γ hΦrank hΦL hΦ0 hΓ j k hjk a b ha hb)

/-- The split bounds stay below the gains: the ordinary bound is at most the pair rank of the
retained coordinates (`ordinary_le_pairRank_stackRows`), which is at most the gain, and the split
bound is at most the gain by `splitImageTerm_le_finrank`. -/
theorem splitImagePair_belowGains : PairBoundBelowGains splitImagePair := by
  intro s L Φ Γ hΦrank hΦL _ hΓ j k hjk a b ha hb
  set p : Profile := ((L 0).rank, (L 1).rank, (L 2).rank) with hp
  set x := Explicit.genericParams.x s with hx
  set y := Explicit.genericParams.x (opp s) with hy
  have hrank : ∀ i, (L i).rank ≤ explicitShape.n i := fun i => (L i).rank_le_height
  let f : Fin 3 → ℕ := fun i => explicitShape.n i - (L i).rank
  let G : (i : Fin 3) → Matrix (Fin (explicitShape.n i)) (Fin (explicitShape.n i))
      Explicit.GenericField := fun i => (Γ i).map (algebraMap ℚ Explicit.GenericField)
  let Z : (i : Fin 3) → Matrix (Fin (f i + explicitShape.n i)) (Fin (explicitShape.n i))
      Explicit.GenericField := fun i => stackRows (Φ i) (G i)
  have hget : ∀ i : Fin 3, p.get i.val = (L i).rank := by
    intro i
    fin_cases i <;> rfl
  have hwidth : ∀ i : Fin 3, width i.val = explicitShape.n i := by
    intro i
    fin_cases i <;> rfl
  have hcorank : ∀ i : Fin 3, corank p i.val = f i := by
    intro i
    fin_cases i <;> rfl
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

/-- The two-block bounds stay below the gains, by `pairedImageTerm_le_finrank`. -/
theorem pairedImageTerm_belowGains : PairBoundBelowGains pairedImageTerm :=
  fun s L Φ Γ hΦrank hΦL _ hΓ _ _ hjk _ _ ha hb =>
    pairedImageTerm_le_finrank s L Φ (fun i => (Γ i).map (algebraMap ℚ Explicit.GenericField))
      hΦrank hΦL hΓ hjk ha hb

/-- The combined pair bound is the larger of the split bound and the two-block bound. -/
theorem combinedPair_eq (p : Profile) (i j a b : ℕ) :
    combinedPair p i j a b = max (splitImagePair p i j a b) (pairedImageTerm p i j a b) := rfl

/-- The combined pair bounds stay below the gains. -/
theorem combinedPair_belowGains : PairBoundBelowGains combinedPair :=
  splitImagePair_belowGains.max pairedImageTerm_belowGains

/-! ## The recurrence of restored images with pair bounds below the gains -/

/-- The recurrence of restored images with pair bounds below the gains and the seeds of quotient
boxes bounds the frozen derivative. Let `B` be a pair bound below the gains, and let `L_i` be maps
over the algebraic closure `F` of `ℚ(z)` with the profile `p = (rank L_0, rank L_1, rank L_2)`. Let
`S` be a strip system whose nodes in each mode `i` are `0, 1, …, p_i`, whose pair bounds for the
modes `j < k` are at most `B p j k`, and whose seed at every state `w ≤ p` is at most
`seedBound p w`. Then the value of `S` is at most the rank of the frozen derivative of the generic
modified core of side `s` in the directions of all factors. -/
theorem value_le_rank_frozenFull_of_belowGains {B : Profile → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hB : PairBoundBelowGains B) (s : Fin 2)
    (L : (i : Fin 3) → Matrix (Fin (explicitShape.n i)) (Fin (explicitShape.n i))
      Explicit.GenericField) (S : StripSystem)
    (hnodes : ∀ i, S.nodes i =
      List.range (Profile.get ((L 0).rank, (L 1).rank, (L 2).rank) i + 1))
    (hpair : ∀ j k a b, j < k → k < 3 →
      a ≤ Profile.get ((L 0).rank, (L 1).rank, (L 2).rank) j →
      b ≤ Profile.get ((L 0).rank, (L 1).rank, (L 2).rank) k →
      S.pair j k a b ≤ B ((L 0).rank, (L 1).rank, (L 2).rank) j k a b)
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
  obtain ⟨Φ, hΦrank, hΦL, hΦ0⟩ : ∃ Φ : (i : Fin 3) → Matrix (Fin (f i))
      (Fin (explicitShape.n i)) Explicit.GenericField, (∀ i, f i ≤ (Φ i).rank) ∧
      (∀ i, Φ i * L i = 0) ∧ ∀ i, Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
        (Set.range fun c : Fin (f i) × Fin (explicitShape.n i) => Φ i c.1 c.2)) ≤
          (f i * (explicitShape.n i - f i) : ℕ) := by
    choose Φ₀ h1 h2 using fun i => exists_left_annihilator (L i)
    choose M _ hM hMΔ using fun i => exists_chart_full (K := ℚ) (Φ₀ i) (h1 i)
    exact ⟨fun i => M i * Φ₀ i, hM, fun i => by rw [Matrix.mul_assoc, h2 i, Matrix.mul_zero],
      hMΔ⟩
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
  -- The pair bounds are at most the gains.
  have hle : ∀ j k : Fin 3, j ≠ k → ∀ a b, a ≤ (L j).rank → b ≤ (L k).rank →
      B p j.val k.val a b ≤ gF j k a b := fun j k hjk a b ha hb =>
    hB s L Φ Γ hΦrank hΦL hΦ0 hΓ j k hjk a b ha hb
  -- The closed tables stay below the gains.
  have htable : ∀ j k : Fin 3, j ≠ k → ∀ t : ℕ → ℕ → ℕ,
      (∀ a < (L j).rank + 1, ∀ b < (L k).rank + 1, t a b ≤ B p j.val k.val a b) →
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

/-! ## Certificates -/

/-- The start of a mode in the certificates is the start of `StripBounds/QuotientSeeds.lean`. -/
theorem seededModeStart_eq (p : Profile) (i k : ℕ) : seededModeStart p i k = modeStart p i k := rfl

/-- The recurrence of restored images of profile `p` with the pair bounds `pair p` and the seed
bound `seedBound p` as seeds: the nodes of mode `i` are `0, 1, …, p_i`. -/
def seededImageSystem (pair : Profile → ℕ → ℕ → ℕ → ℕ → ℕ) (p : Profile) : StripSystem where
  nodes i := List.range (p.get i + 1)
  pair := pair p
  seed b₀ b₁ b₂ := seedBound p (b₀, b₁, b₂)

theorem seededImageSystem_nodes (pair : Profile → ℕ → ℕ → ℕ → ℕ → ℕ) (p : Profile) :
    (seededImageSystem pair p).nodes = imageNodes p none := by
  funext i
  simp [seededImageSystem, imageNodes]

/-- At a state `c ≤ p`, the rank bound of the recurrence `seededImageSystem pair p` is at least the
seed bound. -/
theorem seedBound_le_rank_seededImageSystem (pair : Profile → ℕ → ℕ → ℕ → ℕ → ℕ) {p : Profile}
    {c : ℕ × ℕ × ℕ} (h₀ : c.1 ≤ p.get 0) (h₁ : c.2.1 ≤ p.get 1) (h₂ : c.2.2 ≤ p.get 2) :
    seedBound p c ≤ (seededImageSystem pair p).rank c.1 c.2.1 c.2.2 := by
  have hnode : ∀ i x, x ≤ p.get i → (seededImageSystem pair p).node i x = x := fun i x hx =>
    node_of_nodes (seededImageSystem pair p) (i := i) (n := p.get i) rfl (Nat.lt_succ_of_le hx)
  have := (seededImageSystem pair p).seed_le_rank c.1 c.2.1 c.2.2
  rwa [hnode 0 _ h₀, hnode 1 _ h₁, hnode 2 _ h₂] at this

/-- Soundness of the starting bound: a starting bound accepted by `seededImageStart` at the state
`c` is at most the rank bound of the recurrence `seededImageSystem pair p` there. -/
theorem seededImageStart_sound (pair : Profile → ℕ → ℕ → ℕ → ℕ → ℕ) {p : Profile}
    {kind i k : ℕ} {c : ℕ × ℕ × ℕ} {bStart : ℕ} {bFacts bSteps : List ℕ} {v₀ : ℕ}
    (h : seededImageStart p kind i k c bStart bFacts bSteps = some v₀) :
    v₀ ≤ (seededImageSystem pair p).rank c.1 c.2.1 c.2.2 := by
  have hstart : seedBound p (0, 0, 0) ≤ (seededImageSystem pair p).rank 0 0 0 :=
    seedBound_le_rank_seededImageSystem pair (c := (0, 0, 0)) (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _)
  unfold seededImageStart at h
  split_ifs at h with hk0 hk1 hc1 hk2 hc2 hk3 hc3
  · cases h
    exact Nat.zero_le _
  · obtain rfl := Option.some.inj h
    subst hc1
    exact le_trans (le_seedBound_of_mem (List.mem_cons_self ..)) hstart
  · subst hc2
    exact le_trans (checkBottom_sound le_rfl le_rfl h)
      (le_trans (le_seedBound_of_mem (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hstart)
  · obtain ⟨hi, hk, hc⟩ := hc3
    rw [seededModeStart_eq] at h hc
    subst hc
    have hmem : modeStart p i k ∈ allStarts p :=
      List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
        List.mem_map.mpr ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩⟩
    have hle : bottom 2200 2116 (modeStart p i k).caps (modeStart p i k).widths (some i)
        (modeStart p i k).source ≤ seedBound p (modeStart p i k).state :=
      le_seedBound_of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨modeStart p i k, hmem, rfl⟩)))
    have hst : ∀ m, (if m = i then k else 0) ≤ p.get m := fun m => by
      split_ifs with hm
      · exact hm ▸ hk
      · exact Nat.zero_le _
    exact le_trans (checkBottom_sound le_rfl le_rfl h) (le_trans hle
      (seedBound_le_rank_seededImageSystem pair (hst 0) (hst 1) (hst 2)))

/-- Soundness of the check: an accepted certificate proves that the value of the recurrence
`seededImageSystem pair p` of its profile `p` exceeds `26 (37 - 2) + D(p)`. -/
theorem checkSeededImage_sound {pair : Profile → ℕ → ℕ → ℕ → ℕ → ℕ} {cert : List (List ℕ)}
    (h : checkSeededImage pair cert = true) :
    threshold (certProfile cert) < (seededImageSystem pair (certProfile cert)).value := by
  unfold checkSeededImage at h
  simp only at h
  generalize certProfile cert = p at h ⊢
  split at h
  · rename_i v₀ hv₀
    split at h
    · rename_i v hv
      have hval := (seededImageSystem pair p).checkStrip_sound' (seededImageSystem_nodes pair p)
        rfl (seededImageStart_sound pair hv₀) hv
      exact lt_of_lt_of_le (of_decide_eq_true h) hval
    · cases h
  · cases h

/-- The recurrence `seededImageSystem pair p` with a pair bound below the gains bounds the frozen
derivative. Let `L_i` be maps over the algebraic closure `F` of `ℚ(z)` with the profile
`p = (rank L_0, rank L_1, rank L_2)`. Then the value of `seededImageSystem pair p` is at most the
rank of the frozen derivative of the generic modified core of side `s` in the directions of all
factors. -/
theorem value_seededImageSystem_le_rank_frozenFull {pair : Profile → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hB : PairBoundBelowGains pair) (s : Fin 2)
    (L : (i : Fin 3) → Matrix (Fin (explicitShape.n i)) (Fin (explicitShape.n i))
      Explicit.GenericField) :
    (seededImageSystem pair ((L 0).rank, (L 1).rank, (L 2).rank)).value ≤
      (frozenFull (Explicit.genericParams.x s) (Explicit.genericParams.x (opp s)) L).rank :=
  value_le_rank_frozenFull_of_belowGains hB s L _ (fun _ => rfl)
    (fun _ _ _ _ _ _ _ _ => le_rfl) (fun _ _ _ _ _ _ => le_rfl)

/-- An accepted certificate of `checkSeededImage pair`, for a pair bound below the gains, proves
that the frozen derivative of the generic modified core of side `s`, for maps `L_i` with the
profile of the certificate, has rank greater than `26 (37 - 2) + D(p)`. -/
theorem threshold_lt_rank_frozenFull_of_checkSeededImage {pair : Profile → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hB : PairBoundBelowGains pair) (s : Fin 2)
    (L : (i : Fin 3) → Matrix (Fin (explicitShape.n i)) (Fin (explicitShape.n i))
      Explicit.GenericField)
    {cert : List (List ℕ)} (h : checkSeededImage pair cert = true)
    (hp : certProfile cert = ((L 0).rank, (L 1).rank, (L 2).rank)) :
    threshold ((L 0).rank, (L 1).rank, (L 2).rank) <
      (frozenFull (Explicit.genericParams.x s) (Explicit.genericParams.x (opp s)) L).rank := by
  have hval := checkSeededImage_sound h
  rw [hp] at hval
  exact lt_of_lt_of_le hval (value_seededImageSystem_le_rank_frozenFull hB s L)

end OpenTanuki.Additivity.ExplicitPair.StripBound
