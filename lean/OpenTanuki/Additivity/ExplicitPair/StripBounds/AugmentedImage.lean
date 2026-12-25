import OpenTanuki.Additivity.ExplicitPair.StripBounds.AugmentedSpan

/-!
# Strip bounds: the recurrence of restored images with the joint bounds

Fix a profile `p = (p_0, p_1, p_2)` with coranks `f_i = n_i - p_i`. The recurrence of restored
images of `ProfileChecks/Recurrences.lean` has the nodes `0, 1, …, p_i` in each mode `i`. This
module gives it the pair bound `augmentedImagePair`: the largest of the split bound
`splitImagePair` of `StripBounds/SplitImageCheck.lean`, of the joint bound `augmented` with
a partial cut and base value `ordinaryImagePair`, and, when all image directions are restored, of
the joint bound `augmented` at full widths with base value `min(q, n_i n_j)`.

* A general bridge (`value_le_rank_frozenFull_of_bound`). Every pair bound that stays below the
  gains of the steps, for annihilators `Φ_i` of the images with entries of transcendence degree at
  most `f_i p_i` over `ℚ` and for flags `Γ_i` over `ℚ` whose first `p_i` rows are independent on
  the images, gives a recurrence whose value is at most the rank of the frozen derivative of the
  generic modified core in the directions of all factors.
* The pair bounds `augmentedImagePair` stay below the gains (`augmentedImagePair_le_gain`), so
  the recurrence with these pair bounds and the projected tangent seed
  `1851 + ∏ f_i - ∏ n_i` at the start bounds the frozen derivative
  (`value_le_rank_frozenFull_augmented`, `value_augmentedImageSystem_le_rank_frozenFull`).
* Certificates (`checkAugmentedImage`, `checkAugmentedImage_sound`,
  `threshold_lt_rank_frozenFull_of_checkAugmentedImage`). A certificate lists the profile, the
  start state, the closure steps and the path steps, encoded as in
  `ProfileChecks/Certificate.lean`. An accepted certificate proves that the frozen derivative has
  rank greater than `26 (37 - 2) + D(p)`.
-/

namespace OpenTanuki.Additivity.ExplicitPair.ProfileCheck

/-- The pair bound of the recurrence of restored images with the joint bounds `augmented`: the
largest of the split bound, the joint bound with a partial cut, and, when all image directions
are restored, the joint bound at full widths. Its joint bounds are those of `imagePair`, and in
place of the ordinary bound and the two-block bound of `imagePair` it has the split bound, which
contains the ordinary bound. -/
def augmentedImagePair (p : Profile) (i j a b : ℕ) : ℕ :=
  max (splitImagePair p i j a b)
    (max (augmented (width i) (width j) (width i) (width j) (p.get i) (p.get j) a b
        (ordinaryImagePair p i j a b) false)
      (if a = p.get i ∧ b = p.get j then
        augmented (width i) (width j) (width i) (width j) a b a b
          (min q (width i * width j)) true
      else 0))

/-- The recurrence of restored images of profile `p` with the pair bounds `augmentedImagePair`
and the seed `v₀` at the start: the nodes of mode `i` are `0, 1, …, p_i`. -/
def augmentedImageSystem (p : Profile) (v₀ : ℕ) : StripSystem where
  nodes i := List.range (p.get i + 1)
  pair := augmentedImagePair p
  seed b₀ b₁ b₂ := if b₀ = 0 ∧ b₁ = 0 ∧ b₂ = 0 then v₀ else 0

/-- Checks a certificate of the recurrence of restored images with the pair bounds
`augmentedImagePair`. The rows are the profile, the start state, the closure steps and the path
steps. The path starts with the projected tangent seed at the state `(0, 0, 0)`, or with zero at
any other state, and must end above `26 (37 - 2) + D(p)`. -/
def checkAugmentedImage (cert : List (List ℕ)) : Bool :=
  let p := certProfile cert
  let start := (cert.getD 1 []).getD 0 0
  match checkStrip (imageNodes p none) (augmentedImagePair p) start (cert.getD 2 [])
      (cert.getD 3 []) (if decodeState start = (0, 0, 0) then tangentSeed p else 0) with
  | some v => decide (threshold p < v)
  | none => false

/-- The nodes of `augmentedImageSystem` are those of the recurrence of restored images. -/
theorem augmentedImageSystem_nodes (p : Profile) (v₀ : ℕ) :
    (augmentedImageSystem p v₀).nodes = imageNodes p none := by
  funext i
  simp [augmentedImageSystem, imageNodes]

/-- Soundness of the check: an accepted certificate proves that the value of the recurrence with
the pair bounds `augmentedImagePair` exceeds `26 (37 - 2) + D(p)` for every seed at least the
projected tangent seed. -/
theorem checkAugmentedImage_sound {cert : List (List ℕ)} (h : checkAugmentedImage cert = true)
    {v₀ : ℕ} (hv₀ : tangentSeed (certProfile cert) ≤ v₀) :
    threshold (certProfile cert) < (augmentedImageSystem (certProfile cert) v₀).value := by
  unfold checkAugmentedImage at h
  simp only at h
  generalize certProfile cert = p at h hv₀ ⊢
  split at h
  · rename_i v hv
    set S := augmentedImageSystem p v₀
    have hnode : ∀ i, S.node i 0 = 0 := by
      intro i
      simp [S, StripSystem.node, augmentedImageSystem]
    have hseed : (if decodeState ((cert.getD 1 []).getD 0 0) = (0, 0, 0) then tangentSeed p
        else 0) ≤ S.rank (decodeState ((cert.getD 1 []).getD 0 0)).1
          (decodeState ((cert.getD 1 []).getD 0 0)).2.1
          (decodeState ((cert.getD 1 []).getD 0 0)).2.2 := by
      split_ifs with hstart
      · rw [hstart]
        refine le_trans ?_ (S.seed_le_rank 0 0 0)
        rw [hnode, hnode, hnode]
        simpa [S, augmentedImageSystem] using hv₀
      · exact Nat.zero_le _
    have hval := S.checkStrip_sound' (augmentedImageSystem_nodes p v₀) rfl hseed hv
    exact lt_of_lt_of_le (of_decide_eq_true h) hval
  · cases h

end OpenTanuki.Additivity.ExplicitPair.ProfileCheck

namespace OpenTanuki.Additivity.ExplicitPair.StripBound

open Matrix Module OpenTanuki OpenTanuki.Additivity.ExplicitPair.ProfileCheck

/-- Masking the vectors `(Φ x, G x)` to their first coordinates gives the pair rank of the
truncated vectors. -/
theorem pairRank_mask_stackRows {F : Type*} [Field F] {q f n f' n' a b : ℕ} (ha : a ≤ n)
    (hb : b ≤ n') (Φ : Matrix (Fin f) (Fin n) F) (G : Matrix (Fin n) (Fin n) F)
    (Φ' : Matrix (Fin f') (Fin n') F) (G' : Matrix (Fin n') (Fin n') F) (x : Fin q → Fin n → F)
    (x' : Fin q → Fin n' → F) :
    pairRank (fun h => mask (initial (f + n) (f + a)) (stackRows Φ G *ᵥ x h))
        (fun h => mask (initial (f' + n') (f' + b)) (stackRows Φ' G' *ᵥ x' h)) =
      pairRank (fun h => stackRows Φ (G.submatrix (Fin.castLE ha) id) *ᵥ x h)
        (fun h => stackRows Φ' (G'.submatrix (Fin.castLE hb) id) *ᵥ x' h) := by
  rw [pairRank_mask_initial_eq (Nat.add_le_add_left ha f), pairRank_comm,
    pairRank_mask_initial_eq (Nat.add_le_add_left hb f'), pairRank_comm]
  simp only [truncate_stackRows_mulVec ha, truncate_stackRows_mulVec hb]

/-- At full widths the ordinary pair test with budget `0` is at least `min(53, n_j n_k)`. -/
theorem min_le_ordinary_full {j k : Fin 3} (hjk : j ≠ k) :
    min q (explicitShape.n j * explicitShape.n k) ≤
      ordinary 53 (explicitShape.n j) (explicitShape.n k) (explicitShape.n j)
        (explicitShape.n k) 0 := by
  fin_cases j <;> fin_cases k <;> first | exact absurd rfl hjk | decide +kernel

local notation "𝔽" => Explicit.GenericField

/-- The pair bounds `augmentedImagePair` are at most the gains of the recurrence of restored
images, for annihilators `Φ_i` of the images whose entries generate a field of transcendence
degree at most `f_i p_i` over `ℚ` and for flags `Γ_i` over `ℚ` whose first `p_i` rows are
independent on the images. -/
theorem augmentedImagePair_le_gain (s : Fin 2)
    (L : (i : Fin 3) → Matrix (Fin (explicitShape.n i)) (Fin (explicitShape.n i)) 𝔽)
    (Φ : (i : Fin 3) → Matrix (Fin (explicitShape.n i - (L i).rank)) (Fin (explicitShape.n i)) 𝔽)
    (Γ : (i : Fin 3) → Matrix (Fin (explicitShape.n i)) (Fin (explicitShape.n i)) ℚ)
    (hΦrank : ∀ i, explicitShape.n i - (L i).rank ≤ (Φ i).rank) (hΦL : ∀ i, Φ i * L i = 0)
    (hΦ0 : ∀ i, Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range fun c :
      Fin (explicitShape.n i - (L i).rank) × Fin (explicitShape.n i) => Φ i c.1 c.2)) ≤
        ((explicitShape.n i - (L i).rank) * (explicitShape.n i -
          (explicitShape.n i - (L i).rank)) : ℕ))
    (hΓ : ∀ i, (L i).rank ≤ (((Γ i).map (algebraMap ℚ 𝔽)).submatrix
      (Fin.castLE (L i).rank_le_height) id * L i).rank)
    (j k : Fin 3) (hjk : j ≠ k) (a b : ℕ) (ha : a ≤ (L j).rank) (hb : b ≤ (L k).rank) :
    augmentedImagePair ((L 0).rank, (L 1).rank, (L 2).rank) j.val k.val a b ≤
      finrank 𝔽 ((Submodule.span 𝔽 (Set.range fun t =>
        stackRows (Φ j) ((Γ j).map (algebraMap ℚ 𝔽)) *
          imageFamily (Explicit.genericParams.x s) (Explicit.genericParams.x (opp s)) L j k t *
            (stackRows (Φ k) ((Γ k).map (algebraMap ℚ 𝔽)))ᵀ)).map
        (boxProj (initial (explicitShape.n j - (L j).rank + explicitShape.n j)
          (explicitShape.n j - (L j).rank + a))
          (initial (explicitShape.n k - (L k).rank + explicitShape.n k)
            (explicitShape.n k - (L k).rank + b)))) := by
  classical
  set p : Profile := ((L 0).rank, (L 1).rank, (L 2).rank) with hp
  set f : Fin 3 → ℕ := fun i => explicitShape.n i - (L i).rank with hfdef
  have hrank : ∀ i, (L i).rank ≤ explicitShape.n i := fun i => (L i).rank_le_height
  have hget : ∀ i : Fin 3, p.get i.val = (L i).rank := by
    intro i
    fin_cases i <;> rfl
  have hwidth : ∀ i : Fin 3, width i.val = explicitShape.n i := by
    intro i
    fin_cases i <;> rfl
  have hcorank : ∀ i : Fin 3, corank p i.val = f i := by
    intro i
    fin_cases i <;> rfl
  set G : (i : Fin 3) → Matrix (Fin (explicitShape.n i)) (Fin (explicitShape.n i)) 𝔽 :=
    fun i => (Γ i).map (algebraMap ℚ 𝔽) with hG
  have ha' : a ≤ explicitShape.n j := ha.trans (hrank j)
  have hb' : b ≤ explicitShape.n k := hb.trans (hrank k)
  -- The ordinary bound of the truncated vectors.
  have hord : ∀ a' b' (ha₁ : a' ≤ (L j).rank) (hb₁ : b' ≤ (L k).rank),
      ordinary 53 (explicitShape.n j) (explicitShape.n k) (f j + a') (f k + b')
          (f j * (explicitShape.n j - (f j + a')) + f k * (explicitShape.n k - (f k + b'))) ≤
        pairRank (fun h => stackRows (Φ j) ((G j).submatrix
          (Fin.castLE (ha₁.trans (hrank j))) id) *ᵥ Explicit.genericParams.x s j h)
          (fun h => stackRows (Φ k) ((G k).submatrix
            (Fin.castLE (hb₁.trans (hrank k))) id) *ᵥ Explicit.genericParams.x s k h) := by
    intro a' b' ha₁ hb₁
    have hRj := le_rank_stackRows_submatrix (Φ j) (G j) (L j) (hrank j) ha₁ (hΦrank j) (hΦL j)
      (hΓ j)
    have hRk := le_rank_stackRows_submatrix (Φ k) (G k) (L k) (hrank k) hb₁ (hΦrank k) (hΦL k)
      (hΓ k)
    have key := ordinary_le_pairRank_stackRows s hjk (Φ j) (Φ k) (Γ j) (Γ k)
      (ha₁.trans (hrank j)) (hb₁.trans (hrank k)) hRj hRk
    rw [pairRank_mask_stackRows] at key
    exact key
  refine max_le ?_ (max_le ?_ ?_)
  · -- The split bound.
    refine max_le ?_ ?_
    · have key := ordinary_le_pairRank_stackRows s hjk (Φ j) (Φ k) (Γ j) (Γ k) ha' hb'
        (le_rank_stackRows_submatrix (Φ j) (G j) (L j) (hrank j) ha (hΦrank j) (hΦL j) (hΓ j))
        (le_rank_stackRows_submatrix (Φ k) (G k) (L k) (hrank k) hb (hΦrank k) (hΦL k) (hΓ k))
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
      exact key.trans (pairRank_le_finrank_imageFamily _ _ L _ _ _ _)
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
  · -- The joint bound with a partial cut.
    rw [hwidth, hwidth, hget, hget]
    refine augmented_le_imageGain s L (f := f) (fun _ => rfl) Φ Γ hΦrank hΦL hΦ0 hΓ hjk
      ha hb ?_ (fun h => absurd h Bool.false_ne_true)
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
    exact hord a b ha hb
  · -- The joint bound at full widths.
    split_ifs with hfull
    · obtain ⟨ha2, hb2⟩ := hfull
      rw [hget j] at ha2
      rw [hget k] at hb2
      subst ha2
      subst hb2
      rw [hwidth, hwidth]
      refine augmented_le_imageGain s L (f := f) (fun _ => rfl) Φ Γ hΦrank hΦL hΦ0 hΓ hjk
        ha hb ?_ (fun _ => ⟨rfl, rfl⟩)
      refine (min_le_ordinary_full hjk).trans (le_of_eq_of_le ?_ (hord _ _ ha hb))
      have e1 : f j + (L j).rank = explicitShape.n j := by have := hrank j; simp only [f]; omega
      have e2 : f k + (L k).rank = explicitShape.n k := by have := hrank k; simp only [f]; omega
      rw [e1, e2, Nat.sub_self, Nat.sub_self, Nat.mul_zero, Nat.mul_zero]
    · exact Nat.zero_le _

end OpenTanuki.Additivity.ExplicitPair.StripBound

namespace OpenTanuki.Additivity.ExplicitPair.StripBound

open Matrix Module OpenTanuki OpenTanuki.Additivity.ExplicitPair.ProfileCheck

/-- The recurrence of restored images bounds the frozen derivative for any pair bounds that stay
below the gains. Let `L_i` be maps over the algebraic closure `F` of `ℚ(z)`, with the profile
`p = (rank L_0, rank L_1, rank L_2)` and coranks `f_i = n_i - p_i`. Let `Bnd` be a pair bound
such that, for every family of `f_i × n_i` matrices `Φ_i` of full row rank with `Φ_i L_i = 0`
whose entries generate a field of transcendence degree at most `f_i p_i` over `ℚ`, and for every
family of square matrices `Γ_i` over `ℚ` whose first `p_i` rows times `L_i` have rank `p_i`, the
bound `Bnd p j k a b` is at most the dimension of the projection of the span of the matrices
`Z_j A Z_kᵀ` (with `Z_i = (Φ_i; Γ_i)` and `A` running over `imageFamily`) to the first `f_j + a`
rows and `f_k + b` columns. Let `S` be a strip system whose nodes in each mode `i` are
`0, 1, …, p_i`, whose pair bounds are at most `Bnd p`, and whose seed is at most
`1851 + ∏ f_i - ∏ n_i` at the start and zero elsewhere. Then the value of `S` is at most the rank
of the frozen derivative of the generic modified core of side `s` in the directions of all
factors. -/
theorem value_le_rank_frozenFull_of_bound (s : Fin 2)
    (L : (i : Fin 3) → Matrix (Fin (explicitShape.n i)) (Fin (explicitShape.n i))
      Explicit.GenericField) (Bnd : Profile → ℕ → ℕ → ℕ → ℕ → ℕ)
    (hB : ∀ (Φ : (i : Fin 3) → Matrix (Fin (explicitShape.n i - (L i).rank))
        (Fin (explicitShape.n i)) Explicit.GenericField)
      (Γ : (i : Fin 3) → Matrix (Fin (explicitShape.n i)) (Fin (explicitShape.n i)) ℚ),
      (∀ i, explicitShape.n i - (L i).rank ≤ (Φ i).rank) → (∀ i, Φ i * L i = 0) →
      (∀ i, Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range fun c :
        Fin (explicitShape.n i - (L i).rank) × Fin (explicitShape.n i) => Φ i c.1 c.2)) ≤
          ((explicitShape.n i - (L i).rank) * (explicitShape.n i -
            (explicitShape.n i - (L i).rank)) : ℕ)) →
      (∀ i, (L i).rank ≤ (((Γ i).map (algebraMap ℚ Explicit.GenericField)).submatrix
        (Fin.castLE (L i).rank_le_height) id * L i).rank) →
      ∀ j k : Fin 3, j ≠ k → ∀ a b, a ≤ (L j).rank → b ≤ (L k).rank →
        Bnd ((L 0).rank, (L 1).rank, (L 2).rank) j.val k.val a b ≤
          finrank Explicit.GenericField ((Submodule.span Explicit.GenericField (Set.range fun t =>
            stackRows (Φ j) ((Γ j).map (algebraMap ℚ Explicit.GenericField)) *
              imageFamily (Explicit.genericParams.x s) (Explicit.genericParams.x (opp s)) L j k t *
                (stackRows (Φ k) ((Γ k).map (algebraMap ℚ Explicit.GenericField)))ᵀ)).map
            (boxProj (initial (explicitShape.n j - (L j).rank + explicitShape.n j)
              (explicitShape.n j - (L j).rank + a))
              (initial (explicitShape.n k - (L k).rank + explicitShape.n k)
                (explicitShape.n k - (L k).rank + b)))))
    (S : StripSystem)
    (hnodes : ∀ i, S.nodes i =
      List.range (Profile.get ((L 0).rank, (L 1).rank, (L 2).rank) i + 1))
    (hpair : ∀ j k a b, j < k → k < 3 →
      a ≤ Profile.get ((L 0).rank, (L 1).rank, (L 2).rank) j →
      b ≤ Profile.get ((L 0).rank, (L 1).rank, (L 2).rank) k →
      S.pair j k a b ≤ Bnd ((L 0).rank, (L 1).rank, (L 2).rank) j k a b)
    (hseed : ∀ b₀ b₁ b₂, b₀ ≤ (L 0).rank → b₁ ≤ (L 1).rank → b₂ ≤ (L 2).rank →
      S.seed b₀ b₁ b₂ ≤ if b₀ = 0 ∧ b₁ = 0 ∧ b₂ = 0 then
        tangentSeed ((L 0).rank, (L 1).rank, (L 2).rank) else 0) :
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
  have hwidth : ∀ i : Fin 3, width i.val = explicitShape.n i := by
    intro i
    fin_cases i <;> rfl
  have hcorank : ∀ i : Fin 3, corank p i.val = f i := by
    intro i
    fin_cases i <;> rfl
  -- The pair bounds are at most the gains.
  have hle : ∀ j k : Fin 3, j ≠ k → ∀ a b, a ≤ (L j).rank → b ≤ (L k).rank →
      Bnd p j.val k.val a b ≤ gF j k a b := fun j k hjk a b ha hb =>
    hB Φ Γ hΦrank hΦL hΦ0 hΓ j k hjk a b ha hb
  -- The closed tables stay below the gains.
  have htable : ∀ j k : Fin 3, j ≠ k → ∀ t : ℕ → ℕ → ℕ,
      (∀ a < (L j).rank + 1, ∀ b < (L k).rank + 1, t a b ≤ Bnd p j.val k.val a b) →
      ∀ a < (L j).rank + 1, ∀ b < (L k).rank + 1,
        closeTable ((L j).rank + 1) ((L k).rank + 1) t a b ≤ gF j k a b := by
    intro j k hjk t ht
    refine closeTable_le_finrank_boxProj _ (hrank j) (hrank k) (fun I J => hex j k hjk I J) t ?_
    intro a ha b hb
    exact (ht a ha b hb).trans (hle j k hjk a b (Nat.lt_succ_iff.mp ha) (Nat.lt_succ_iff.mp hb))
  -- The seeds.
  have hseed' : ∀ c₀ c₁ c₂, c₀ < S.size 0 → c₁ < S.size 1 → c₂ < S.size 2 →
      S.seed (S.node 0 c₀) (S.node 1 c₁) (S.node 2 c₂) ≤ U c₀ c₁ c₂ := by
    intro c₀ c₁ c₂ h₀ h₁ h₂
    rw [hsize] at h₀ h₁ h₂
    rw [hnode 0 c₀ h₀, hnode 1 c₁ h₁, hnode 2 c₂ h₂]
    refine (hseed c₀ c₁ c₂ (Nat.lt_succ_iff.mp h₀) (Nat.lt_succ_iff.mp h₁)
      (Nat.lt_succ_iff.mp h₂)).trans ?_
    split_ifs with hc
    · obtain ⟨rfl, rfl, rfl⟩ := hc
      have key := tangentSeed_le_finrank_map_boxMask s L Φ G hΦrank hΦL
      have e : tangentSeed p = 1851 + f 0 * f 1 * f 2 - 12 * 12 * 13 := rfl
      rw [e]
      simpa only [U, W', W, Z, Nat.add_zero] using key
    · exact Nat.zero_le _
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

/-- The recurrence of restored images with the pair bounds `augmentedImagePair` bounds the frozen
derivative. Let `L_i` be maps over the algebraic closure `F` of `ℚ(z)` with the profile
`p = (rank L_0, rank L_1, rank L_2)`. Let `S` be a strip system whose nodes in each mode `i` are
`0, 1, …, p_i`, whose pair bounds for the modes `j < k` are at most `augmentedImagePair p j k`,
and whose seed is at most `1851 + ∏ f_i - ∏ n_i` at the start and zero elsewhere. Then the value
of `S` is at most the rank of the frozen derivative of the generic modified core of side `s` in
the directions of all factors. -/
theorem value_le_rank_frozenFull_augmented (s : Fin 2)
    (L : (i : Fin 3) → Matrix (Fin (explicitShape.n i)) (Fin (explicitShape.n i))
      Explicit.GenericField) (S : StripSystem)
    (hnodes : ∀ i, S.nodes i =
      List.range (Profile.get ((L 0).rank, (L 1).rank, (L 2).rank) i + 1))
    (hpair : ∀ j k a b, j < k → k < 3 →
      a ≤ Profile.get ((L 0).rank, (L 1).rank, (L 2).rank) j →
      b ≤ Profile.get ((L 0).rank, (L 1).rank, (L 2).rank) k →
      S.pair j k a b ≤ augmentedImagePair ((L 0).rank, (L 1).rank, (L 2).rank) j k a b)
    (hseed : ∀ b₀ b₁ b₂, b₀ ≤ (L 0).rank → b₁ ≤ (L 1).rank → b₂ ≤ (L 2).rank →
      S.seed b₀ b₁ b₂ ≤ if b₀ = 0 ∧ b₁ = 0 ∧ b₂ = 0 then
        tangentSeed ((L 0).rank, (L 1).rank, (L 2).rank) else 0) :
    S.value ≤
      (frozenFull (Explicit.genericParams.x s) (Explicit.genericParams.x (opp s)) L).rank :=
  value_le_rank_frozenFull_of_bound s L augmentedImagePair
    (fun Φ Γ hΦrank hΦL hΦ0 hΓ j k hjk a b ha hb =>
      augmentedImagePair_le_gain s L Φ Γ hΦrank hΦL hΦ0 hΓ j k hjk a b ha hb)
    S hnodes hpair hseed

/-- The recurrence of restored images with the pair bounds `augmentedImagePair` and a seed `v₀` at
most `1851 + ∏ f_i - ∏ n_i` has value at most the rank of the frozen derivative of the generic
modified core of side `s` in the directions of all factors. -/
theorem value_augmentedImageSystem_le_rank_frozenFull (s : Fin 2)
    (L : (i : Fin 3) → Matrix (Fin (explicitShape.n i)) (Fin (explicitShape.n i))
      Explicit.GenericField)
    {v₀ : ℕ} (hv₀ : v₀ ≤ tangentSeed ((L 0).rank, (L 1).rank, (L 2).rank)) :
    (augmentedImageSystem ((L 0).rank, (L 1).rank, (L 2).rank) v₀).value ≤
      (frozenFull (Explicit.genericParams.x s) (Explicit.genericParams.x (opp s)) L).rank :=
  value_le_rank_frozenFull_augmented s L _ (fun _ => rfl) (fun _ _ _ _ _ _ _ _ => le_rfl)
    (fun b₀ b₁ b₂ _ _ _ => by
      show (if b₀ = 0 ∧ b₁ = 0 ∧ b₂ = 0 then v₀ else 0) ≤ _
      split_ifs
      · exact hv₀
      · exact le_rfl)

/-- An accepted certificate of the recurrence with the pair bounds `augmentedImagePair` proves
that the frozen derivative of the generic modified core of side `s`, for maps `L_i` with the
profile of the certificate, has rank greater than `26 (37 - 2) + D(p)`. -/
theorem threshold_lt_rank_frozenFull_of_checkAugmentedImage (s : Fin 2)
    (L : (i : Fin 3) → Matrix (Fin (explicitShape.n i)) (Fin (explicitShape.n i))
      Explicit.GenericField)
    {cert : List (List ℕ)} (h : checkAugmentedImage cert = true)
    (hp : certProfile cert = ((L 0).rank, (L 1).rank, (L 2).rank)) :
    threshold ((L 0).rank, (L 1).rank, (L 2).rank) <
      (frozenFull (Explicit.genericParams.x s) (Explicit.genericParams.x (opp s)) L).rank := by
  have hval := checkAugmentedImage_sound h (le_refl (tangentSeed (certProfile cert)))
  rw [hp] at hval
  exact lt_of_lt_of_le hval (value_augmentedImageSystem_le_rank_frozenFull s L le_rfl)

end OpenTanuki.Additivity.ExplicitPair.StripBound
