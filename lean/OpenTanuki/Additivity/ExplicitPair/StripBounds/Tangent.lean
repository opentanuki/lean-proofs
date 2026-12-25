import OpenTanuki.Additivity.ExplicitPair.StripBounds.Steps
import OpenTanuki.Additivity.ExplicitPair.StripBounds.PairLocus
import OpenTanuki.Additivity.ExplicitPair.StripBounds.FullRank
import OpenTanuki.Tensor.Transform
import OpenTanuki.Tensor.TranscendenceDegree

/-!
# Strip bounds: tangent spaces of sums of pure tensors

Let `T := ∑_h u_h ⊗ v_h ⊗ w_h` be a sum of pure tensors over a field `L`. Its tangent space
(`cpTangent`) is spanned by the pure tensors obtained from one term by replacing one of its
three factors by an arbitrary vector. In the strip comparisons the factors are projected core
factors in a box where every mode is quotiented by the image of its map. There every shift term
vanishes, so the frozen derivative of the projected expression has this tangent space as its
image, and the strip recurrence bounds its dimension.

* Seeds. Let `K ⊆ L` be fields of characteristic zero such that `L` has finite transcendence
  degree over `K`. Then the entries of `T` have transcendence degree over `K` at most the
  dimension of the tangent space (`trdeg_entrySet_le_finrank_cpTangent`), because every
  `K`-derivation maps `T` into the tangent space by Leibniz's rule. Projecting the factors by
  surjective matrices maps the tangent space onto the tangent space at the projected factors
  (`map_transformLin_cpTangent`). From raw widths `(n₀, n₁, n₂)` to widths `(m₀, m₁, m₂)` this
  loses at most `n₀ n₁ n₂ - m₀ m₁ m₂` (`finrank_cpTangent_le_add`), which gives the raw seed
  `J - ∏ n_i + ∏ m_i` from a lower bound `J` on the transcendence degree of the raw entries.
* Steps. For a box `I₀ × I₁ × I₂` of retained coordinates, `boxTangent` is the projection of the
  tangent space to the box. Adding a coordinate `x` to `I₀` raises its dimension by at least the
  pair rank of the factors `v_h` and `w_h` restricted to `I₁` and `I₂`. Indeed the tangent
  vectors `e_x ⊗ v_h ⊗ w_h` give a copy of their pair span in the slice of `x`, which lies in the
  kernel of the projection back to the smaller box (`finrank_boxTangent_add_le₀`). The same holds
  in the other two modes (`finrank_boxTangent_add_le₁`, `finrank_boxTangent_add_le₂`).
-/

namespace OpenTanuki.Additivity.ExplicitPair.StripBound

open Matrix Module OpenTanuki

variable {L : Type*} [Field L]

/-- The transform `T ↦ (P ⊗ Q ⊗ S) T` of tensors as a linear map. -/
def transformLin {m n k m' n' k' : ℕ} (P : Matrix (Fin m') (Fin m) L)
    (Q : Matrix (Fin n') (Fin n) L) (S : Matrix (Fin k') (Fin k) L) :
    Tensor m n k L →ₗ[L] Tensor m' n' k' L where
  toFun T := T.transform P Q S
  map_add' T T' := by
    funext i j o
    simp only [Tensor.transform_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c T := by
    funext i j o
    simp only [Tensor.transform_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring

/-- The linear map `transformLin P Q S` is the transform by `P`, `Q` and `S`. -/
theorem transformLin_apply {m n k m' n' k' : ℕ} (P : Matrix (Fin m') (Fin m) L)
    (Q : Matrix (Fin n') (Fin n) L) (S : Matrix (Fin k') (Fin k) L) (T : Tensor m n k L) :
    transformLin P Q S T = T.transform P Q S := rfl

/-- The space of tensors of format `m × n × k` has dimension `m n k`. -/
theorem finrank_tensor (m n k : ℕ) : finrank L (Tensor m n k L) = m * n * k := by
  simp [Tensor, Module.finrank_pi_fintype, mul_assoc]

/-- The tangent space at the sum `∑_h u_h ⊗ v_h ⊗ w_h`: the span of the pure tensors obtained
from one term by replacing one of its three factors by an arbitrary vector. -/
def cpTangent {q n₀ n₁ n₂ : ℕ} (u : Fin q → Fin n₀ → L) (v : Fin q → Fin n₁ → L)
    (w : Fin q → Fin n₂ → L) : Submodule L (Tensor n₀ n₁ n₂ L) :=
  Submodule.span L ((Set.range fun p : Fin q × (Fin n₀ → L) => Tensor.pure p.2 (v p.1) (w p.1)) ∪
    (Set.range fun p : Fin q × (Fin n₁ → L) => Tensor.pure (u p.1) p.2 (w p.1)) ∪
    (Set.range fun p : Fin q × (Fin n₂ → L) => Tensor.pure (u p.1) (v p.1) p.2))

/-- Replacing the first factor of a term by any vector gives a tangent vector. -/
theorem pure_mem_cpTangent_left {q n₀ n₁ n₂ : ℕ} (u : Fin q → Fin n₀ → L)
    (v : Fin q → Fin n₁ → L) (w : Fin q → Fin n₂ → L) (h : Fin q) (e : Fin n₀ → L) :
    Tensor.pure e (v h) (w h) ∈ cpTangent u v w :=
  Submodule.subset_span (Or.inl (Or.inl ⟨(h, e), rfl⟩))

/-- Replacing the second factor of a term by any vector gives a tangent vector. -/
theorem pure_mem_cpTangent_mid {q n₀ n₁ n₂ : ℕ} (u : Fin q → Fin n₀ → L)
    (v : Fin q → Fin n₁ → L) (w : Fin q → Fin n₂ → L) (h : Fin q) (e : Fin n₁ → L) :
    Tensor.pure (u h) e (w h) ∈ cpTangent u v w :=
  Submodule.subset_span (Or.inl (Or.inr ⟨(h, e), rfl⟩))

/-- Replacing the third factor of a term by any vector gives a tangent vector. -/
theorem pure_mem_cpTangent_right {q n₀ n₁ n₂ : ℕ} (u : Fin q → Fin n₀ → L)
    (v : Fin q → Fin n₁ → L) (w : Fin q → Fin n₂ → L) (h : Fin q) (e : Fin n₂ → L) :
    Tensor.pure (u h) (v h) e ∈ cpTangent u v w :=
  Submodule.subset_span (Or.inr ⟨(h, e), rfl⟩)

/-- The tensor flattened to a vector indexed by positions. -/
def flatten (m n k : ℕ) : Tensor m n k L →ₗ[L] (Fin m × Fin n × Fin k → L) where
  toFun T p := T p.1 p.2.1 p.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The dimension of the tangent space bounds the transcendence degree of the entries. Let
`K ⊆ L` be fields of characteristic zero such that `L` has finite transcendence degree over `K`.
Then the entries of `∑_h u_h ⊗ v_h ⊗ w_h` generate a field of transcendence degree over `K` at
most the dimension of the tangent space at this sum. -/
theorem trdeg_entrySet_le_finrank_cpTangent {K : Type*} [Field K] [CharZero K] [Algebra K L]
    [FinTrdeg K L] {q n₀ n₁ n₂ : ℕ} (u : Fin q → Fin n₀ → L) (v : Fin q → Fin n₁ → L)
    (w : Fin q → Fin n₂ → L) :
    Algebra.trdeg K (IntermediateField.adjoin K
        (Tensor.entrySet (∑ h, Tensor.pure (u h) (v h) (w h)))) ≤
      (finrank L (cpTangent u v w) : Cardinal) := by
  classical
  set T := ∑ h, Tensor.pure (u h) (v h) (w h)
  obtain ⟨s, hs⟩ := exists_finset_isTranscendenceBasis K L
  have hz : AlgebraicIndependent K ((↑) : s → L) := hs.1
  have halg : ∀ y : L, IsAlgebraic (IntermediateField.adjoin K (Set.range ((↑) : s → L))) y :=
    fun y => hs.isAlgebraic_field.isAlgebraic y
  set D := OpenTanuki.algebraicDerivation hz halg
  have h1 := OpenTanuki.trdeg_adjoin_le_rank_algebraicDerivation hz halg
    (fun p : Fin n₀ × Fin n₁ × Fin n₂ => T p.1 p.2.1 p.2.2)
  refine h1.trans (Nat.cast_le.mpr ?_)
  rw [Matrix.rank_eq_finrank_span_cols]
  -- Each column is the flattening of a tangent vector.
  let DT : s → Tensor n₀ n₁ n₂ L := fun j i₀ i₁ i₂ => D j (T i₀ i₁ i₂)
  have hDT : ∀ j, DT j ∈ cpTangent u v w := by
    intro j
    have : DT j = ∑ h, (Tensor.pure (fun i => D j (u h i)) (v h) (w h) +
        Tensor.pure (u h) (fun i => D j (v h i)) (w h) +
        Tensor.pure (u h) (v h) (fun i => D j (w h i))) := by
      funext i₀ i₁ i₂
      simp only [DT, T, Finset.sum_apply, Tensor.pure, map_sum, Derivation.leibniz, smul_eq_mul,
        Pi.add_apply]
      refine Finset.sum_congr rfl fun h _ => ?_
      ring
    rw [this]
    exact Submodule.sum_mem _ fun h _ => add_mem (add_mem (pure_mem_cpTangent_left u v w h _)
      (pure_mem_cpTangent_mid u v w h _)) (pure_mem_cpTangent_right u v w h _)
  have hcols : Set.range (Matrix.of fun (p : Fin n₀ × Fin n₁ × Fin n₂) (j : s) =>
      D j (T p.1 p.2.1 p.2.2)).col = flatten n₀ n₁ n₂ '' Set.range DT := by
    rw [← Set.range_comp]
    rfl
  rw [hcols, ← Submodule.map_span]
  refine (Submodule.finrank_map_le _ _).trans (Submodule.finrank_mono ?_)
  rw [Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  exact hDT j


/-- Projecting by surjective matrices maps the tangent space onto the tangent space at the
projected factors. -/
theorem map_transformLin_cpTangent {q n₀ n₁ n₂ m₀ m₁ m₂ : ℕ} (u : Fin q → Fin n₀ → L)
    (v : Fin q → Fin n₁ → L) (w : Fin q → Fin n₂ → L) (P : Matrix (Fin m₀) (Fin n₀) L)
    (Q : Matrix (Fin m₁) (Fin n₁) L) (S : Matrix (Fin m₂) (Fin n₂) L)
    (hP : Function.Surjective P.mulVec) (hQ : Function.Surjective Q.mulVec)
    (hS : Function.Surjective S.mulVec) :
    (cpTangent u v w).map (transformLin P Q S) =
      cpTangent (fun h => P *ᵥ u h) (fun h => Q *ᵥ v h) (fun h => S *ᵥ w h) := by
  rw [cpTangent, cpTangent, Submodule.map_span, Set.image_union, Set.image_union]
  congr 2
  · congr 1
    · ext T
      simp only [Set.mem_image, Set.mem_range, Prod.exists, transformLin_apply]
      constructor
      · rintro ⟨_, ⟨h, e, rfl⟩, rfl⟩
        exact ⟨h, P *ᵥ e, (Tensor.transform_pure _ _ _ _ _ _).symm⟩
      · rintro ⟨h, e, rfl⟩
        obtain ⟨e', rfl⟩ := hP e
        exact ⟨_, ⟨h, e', rfl⟩, Tensor.transform_pure _ _ _ _ _ _⟩
    · ext T
      simp only [Set.mem_image, Set.mem_range, Prod.exists, transformLin_apply]
      constructor
      · rintro ⟨_, ⟨h, e, rfl⟩, rfl⟩
        exact ⟨h, Q *ᵥ e, (Tensor.transform_pure _ _ _ _ _ _).symm⟩
      · rintro ⟨h, e, rfl⟩
        obtain ⟨e', rfl⟩ := hQ e
        exact ⟨_, ⟨h, e', rfl⟩, Tensor.transform_pure _ _ _ _ _ _⟩
  · ext T
    simp only [Set.mem_image, Set.mem_range, Prod.exists, transformLin_apply]
    constructor
    · rintro ⟨_, ⟨h, e, rfl⟩, rfl⟩
      exact ⟨h, S *ᵥ e, (Tensor.transform_pure _ _ _ _ _ _).symm⟩
    · rintro ⟨h, e, rfl⟩
      obtain ⟨e', rfl⟩ := hS e
      exact ⟨_, ⟨h, e', rfl⟩, Tensor.transform_pure _ _ _ _ _ _⟩

/-- The raw seed. Projecting by matrices of full row rank from raw widths `(n₀, n₁, n₂)` to
widths `(m₀, m₁, m₂)` lowers the dimension of the tangent space by at most
`n₀ n₁ n₂ - m₀ m₁ m₂`. -/
theorem finrank_cpTangent_le_add {q n₀ n₁ n₂ m₀ m₁ m₂ : ℕ} (u : Fin q → Fin n₀ → L)
    (v : Fin q → Fin n₁ → L) (w : Fin q → Fin n₂ → L) (P : Matrix (Fin m₀) (Fin n₀) L)
    (Q : Matrix (Fin m₁) (Fin n₁) L) (S : Matrix (Fin m₂) (Fin n₂) L)
    (hP : m₀ ≤ P.rank) (hQ : m₁ ≤ Q.rank) (hS : m₂ ≤ S.rank) :
    finrank L (cpTangent u v w) ≤
      finrank L (cpTangent (fun h => P *ᵥ u h) (fun h => Q *ᵥ v h) (fun h => S *ᵥ w h)) +
        (n₀ * n₁ * n₂ - m₀ * m₁ * m₂) := by
  have hsurj : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) L), m ≤ A.rank →
      Function.Surjective A.mulVec := fun A hA => by
    rw [Matrix.mulVec_surjective_iff_rank_eq_card, Fintype.card_fin]
    exact le_antisymm (A.rank_le_height.trans (by simp)) hA
  obtain ⟨RP, hRP⟩ := exists_mul_eq_one P hP
  obtain ⟨RQ, hRQ⟩ := exists_mul_eq_one Q hQ
  obtain ⟨RS, hRS⟩ := exists_mul_eq_one S hS
  have hT : Function.Surjective (transformLin P Q S) := fun T' =>
    ⟨T'.transform RP RQ RS, by
      rw [transformLin_apply, Tensor.transform_transform, hRP, hRQ, hRS, Tensor.transform_one]⟩
  have := finrank_le_finrank_map_add (cpTangent u v w) (transformLin P Q S) hT
  rwa [map_transformLin_cpTangent u v w P Q S (hsurj P hP) (hsurj Q hQ) (hsurj S hS),
    finrank_tensor, finrank_tensor] at this


/-! ## Boxes of retained coordinates -/

/-- The diagonal matrix of zeros and ones that keeps the coordinates in `I`. -/
def keep {n : ℕ} (I : Finset (Fin n)) : Matrix (Fin n) (Fin n) L :=
  Matrix.diagonal fun i => if i ∈ I then 1 else 0

/-- Multiplying by `keep I` masks the coordinates outside `I`. -/
theorem keep_mulVec {n : ℕ} (I : Finset (Fin n)) (x : Fin n → L) : keep I *ᵥ x = mask I x :=
  (mask_eq_mulVec I x).symm

/-- For `I ⊆ J`, keeping `J` and then `I` keeps `I`. -/
theorem keep_mul_keep {n : ℕ} {I J : Finset (Fin n)} (hIJ : I ⊆ J) :
    keep (L := L) I * keep J = keep I := by
  rw [keep, keep, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hi : i ∈ I
  · simp [hi, hIJ hi]
  · simp [hi]

/-- The tensors with all coordinates outside the box `I₀ × I₁ × I₂` replaced by zero. -/
def boxMask {n₀ n₁ n₂ : ℕ} (I₀ : Finset (Fin n₀)) (I₁ : Finset (Fin n₁)) (I₂ : Finset (Fin n₂)) :
    Tensor n₀ n₁ n₂ L →ₗ[L] Tensor n₀ n₁ n₂ L :=
  transformLin (keep I₀) (keep I₁) (keep I₂)

/-- The tangent space projected to the box `I₀ × I₁ × I₂` of retained coordinates. -/
def boxTangent {q n₀ n₁ n₂ : ℕ} (u : Fin q → Fin n₀ → L) (v : Fin q → Fin n₁ → L)
    (w : Fin q → Fin n₂ → L) (I₀ : Finset (Fin n₀)) (I₁ : Finset (Fin n₁))
    (I₂ : Finset (Fin n₂)) : Submodule L (Tensor n₀ n₁ n₂ L) :=
  (cpTangent u v w).map (boxMask I₀ I₁ I₂)

/-- The box mask of a pure tensor is the pure tensor of the masked factors. -/
theorem boxMask_pure {n₀ n₁ n₂ : ℕ} (I₀ : Finset (Fin n₀)) (I₁ : Finset (Fin n₁))
    (I₂ : Finset (Fin n₂)) (a : Fin n₀ → L) (b : Fin n₁ → L) (c : Fin n₂ → L) :
    boxMask I₀ I₁ I₂ (Tensor.pure a b c) = Tensor.pure (mask I₀ a) (mask I₁ b) (mask I₂ c) := by
  rw [boxMask, transformLin_apply, Tensor.transform_pure, keep_mulVec, keep_mulVec, keep_mulVec]

/-- Projecting the tangent space of a box to a smaller box gives the tangent space of the smaller
box. -/
theorem map_boxTangent {q n₀ n₁ n₂ : ℕ} (u : Fin q → Fin n₀ → L) (v : Fin q → Fin n₁ → L)
    (w : Fin q → Fin n₂ → L) {I₀ J₀ : Finset (Fin n₀)} {I₁ J₁ : Finset (Fin n₁)}
    {I₂ J₂ : Finset (Fin n₂)} (h₀ : I₀ ⊆ J₀) (h₁ : I₁ ⊆ J₁) (h₂ : I₂ ⊆ J₂) :
    (boxTangent u v w J₀ J₁ J₂).map (boxMask I₀ I₁ I₂) = boxTangent u v w I₀ I₁ I₂ := by
  rw [boxTangent, boxTangent, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun T => ?_
  simp only [LinearMap.comp_apply, boxMask, transformLin_apply, Tensor.transform_transform,
    keep_mul_keep h₀, keep_mul_keep h₁, keep_mul_keep h₂]

/-- The tangent space of the full box is the whole tangent space. -/
theorem boxTangent_univ {q n₀ n₁ n₂ : ℕ} (u : Fin q → Fin n₀ → L) (v : Fin q → Fin n₁ → L)
    (w : Fin q → Fin n₂ → L) : boxTangent u v w Finset.univ Finset.univ Finset.univ =
      cpTangent u v w := by
  have hk : ∀ n, keep (L := L) (Finset.univ : Finset (Fin n)) = 1 := by
    intro n
    simp [keep]
  have : boxMask (L := L) (Finset.univ : Finset (Fin n₀)) (Finset.univ : Finset (Fin n₁))
      (Finset.univ : Finset (Fin n₂)) = LinearMap.id := by
    refine LinearMap.ext fun T => ?_
    simp [boxMask, transformLin_apply, hk]
  rw [boxTangent, this, Submodule.map_id]

/-- The core of a step: copies of a space `W` inside `T` that `ρ` kills. -/
theorem finrank_map_add_le_of_slice {V V' M : Type*} [AddCommGroup V] [Module L V]
    [FiniteDimensional L V] [AddCommGroup V'] [Module L V'] [AddCommGroup M] [Module L M]
    [FiniteDimensional L M] (T : Submodule L V) (ρ : V →ₗ[L] V') (W : Submodule L M)
    (Φ : M →ₗ[L] V) (hΦ : Function.Injective Φ) (hW : ∀ m ∈ W, Φ m ∈ T)
    (hρ : ∀ m, ρ (Φ m) = 0) : finrank L (T.map ρ) + finrank L W ≤ finrank L T :=
  finrank_map_add_le_of_injective T ρ (Φ.comp W.subtype)
    (hΦ.comp Subtype.val_injective) (fun m => hW m m.2) (fun m => hρ m)

/-- The step in mode `0`. Adding a coordinate `x` of mode `0` to a box raises the dimension of
the projected tangent space by at least the pair rank of the other two factors on the box. -/
theorem finrank_boxTangent_add_le₀ {q n₀ n₁ n₂ : ℕ} (u : Fin q → Fin n₀ → L)
    (v : Fin q → Fin n₁ → L) (w : Fin q → Fin n₂ → L) {I₀ : Finset (Fin n₀)}
    (I₁ : Finset (Fin n₁)) (I₂ : Finset (Fin n₂)) {x : Fin n₀} (hx : x ∉ I₀) :
    finrank L (boxTangent u v w I₀ I₁ I₂) +
        pairRank (fun h => mask I₁ (v h)) (fun h => mask I₂ (w h)) ≤
      finrank L (boxTangent u v w (insert x I₀) I₁ I₂) := by
  classical
  let Φ : Matrix (Fin n₁) (Fin n₂) L →ₗ[L] Tensor n₀ n₁ n₂ L :=
    { toFun := fun M i j o => if i = x then M j o else 0
      map_add' := fun M N => by
        funext i j o
        by_cases hi : i = x <;> simp [hi]
      map_smul' := fun c M => by
        funext i j o
        by_cases hi : i = x <;> simp [hi] }
  have hΦ : ∀ M i j o, Φ M i j o = if i = x then M j o else 0 := fun _ _ _ _ => rfl
  rw [← map_boxTangent u v w (Finset.subset_insert x I₀) subset_rfl subset_rfl]
  refine finrank_map_add_le_of_slice _ _ _ Φ ?_ ?_ ?_
  · intro M N hMN
    ext j o
    have := congrFun (congrFun (congrFun hMN x) j) o
    simpa [hΦ] using this
  · intro M hM
    refine Submodule.span_induction (p := fun M _ => Φ M ∈ boxTangent u v w (insert x I₀) I₁ I₂)
      ?_ (by simp) (fun _ _ _ _ h1 h2 => by rw [map_add]; exact add_mem h1 h2)
      (fun c _ _ h => by rw [map_smul]; exact Submodule.smul_mem _ c h) hM
    rintro _ ⟨h, rfl⟩
    refine ⟨Tensor.pure (Pi.single x 1) (v h) (w h), pure_mem_cpTangent_left u v w h _, ?_⟩
    rw [boxMask_pure]
    funext i j o
    have hm : mask (insert x I₀) (Pi.single x (1 : L)) = Pi.single x 1 := by
      funext i'
      by_cases hi : i' = x
      · subst hi
        simp [mask]
      · simp [mask, hi]
    rw [hm, hΦ]
    by_cases hi : i = x
    · subst hi
      simp [Tensor.pure, vecMulVec_apply]
    · simp [Tensor.pure, hi]
  · intro M
    funext i j o
    simp only [boxMask, transformLin_apply, Tensor.transform_apply, keep, Matrix.diagonal_apply,
      ite_mul, one_mul, zero_mul, hΦ]
    by_cases hi : i = x
    · subst hi
      simp [hx]
    · simp [hi]


/-- The step in mode `1`. Adding a coordinate `x` of mode `1` to a box raises the dimension of
the projected tangent space by at least the pair rank of the other two factors on the box. -/
theorem finrank_boxTangent_add_le₁ {q n₀ n₁ n₂ : ℕ} (u : Fin q → Fin n₀ → L)
    (v : Fin q → Fin n₁ → L) (w : Fin q → Fin n₂ → L) (I₀ : Finset (Fin n₀))
    {I₁ : Finset (Fin n₁)} (I₂ : Finset (Fin n₂)) {x : Fin n₁} (hx : x ∉ I₁) :
    finrank L (boxTangent u v w I₀ I₁ I₂) +
        pairRank (fun h => mask I₀ (u h)) (fun h => mask I₂ (w h)) ≤
      finrank L (boxTangent u v w I₀ (insert x I₁) I₂) := by
  classical
  let Φ : Matrix (Fin n₀) (Fin n₂) L →ₗ[L] Tensor n₀ n₁ n₂ L :=
    { toFun := fun M i j o => if j = x then M i o else 0
      map_add' := fun M N => by
        funext i j o
        by_cases hj : j = x <;> simp [hj]
      map_smul' := fun c M => by
        funext i j o
        by_cases hj : j = x <;> simp [hj] }
  have hΦ : ∀ M i j o, Φ M i j o = if j = x then M i o else 0 := fun _ _ _ _ => rfl
  rw [← map_boxTangent u v w subset_rfl (Finset.subset_insert x I₁) subset_rfl]
  refine finrank_map_add_le_of_slice _ _ _ Φ ?_ ?_ ?_
  · intro M N hMN
    ext i o
    have := congrFun (congrFun (congrFun hMN i) x) o
    simpa [hΦ] using this
  · intro M hM
    refine Submodule.span_induction (p := fun M _ => Φ M ∈ boxTangent u v w I₀ (insert x I₁) I₂)
      ?_ (by simp) (fun _ _ _ _ h1 h2 => by rw [map_add]; exact add_mem h1 h2)
      (fun c _ _ h => by rw [map_smul]; exact Submodule.smul_mem _ c h) hM
    rintro _ ⟨h, rfl⟩
    refine ⟨Tensor.pure (u h) (Pi.single x 1) (w h), pure_mem_cpTangent_mid u v w h _, ?_⟩
    rw [boxMask_pure]
    funext i j o
    have hm : mask (insert x I₁) (Pi.single x (1 : L)) = Pi.single x 1 := by
      funext j'
      by_cases hj : j' = x
      · subst hj
        simp [mask]
      · simp [mask, hj]
    rw [hm, hΦ]
    by_cases hj : j = x
    · subst hj
      simp [Tensor.pure, vecMulVec_apply]
    · simp [Tensor.pure, hj]
  · intro M
    funext i j o
    simp only [boxMask, transformLin_apply, Tensor.transform_apply, keep, Matrix.diagonal_apply,
      ite_mul, one_mul, zero_mul, hΦ]
    by_cases hj : j = x
    · subst hj
      simp [hx]
    · simp [hj]

/-- The step in mode `2`. Adding a coordinate `x` of mode `2` to a box raises the dimension of
the projected tangent space by at least the pair rank of the other two factors on the box. -/
theorem finrank_boxTangent_add_le₂ {q n₀ n₁ n₂ : ℕ} (u : Fin q → Fin n₀ → L)
    (v : Fin q → Fin n₁ → L) (w : Fin q → Fin n₂ → L) (I₀ : Finset (Fin n₀))
    (I₁ : Finset (Fin n₁)) {I₂ : Finset (Fin n₂)} {x : Fin n₂} (hx : x ∉ I₂) :
    finrank L (boxTangent u v w I₀ I₁ I₂) +
        pairRank (fun h => mask I₀ (u h)) (fun h => mask I₁ (v h)) ≤
      finrank L (boxTangent u v w I₀ I₁ (insert x I₂)) := by
  classical
  let Φ : Matrix (Fin n₀) (Fin n₁) L →ₗ[L] Tensor n₀ n₁ n₂ L :=
    { toFun := fun M i j o => if o = x then M i j else 0
      map_add' := fun M N => by
        funext i j o
        by_cases ho : o = x <;> simp [ho]
      map_smul' := fun c M => by
        funext i j o
        by_cases ho : o = x <;> simp [ho] }
  have hΦ : ∀ M i j o, Φ M i j o = if o = x then M i j else 0 := fun _ _ _ _ => rfl
  rw [← map_boxTangent u v w subset_rfl subset_rfl (Finset.subset_insert x I₂)]
  refine finrank_map_add_le_of_slice _ _ _ Φ ?_ ?_ ?_
  · intro M N hMN
    ext i j
    have := congrFun (congrFun (congrFun hMN i) j) x
    simpa [hΦ] using this
  · intro M hM
    refine Submodule.span_induction (p := fun M _ => Φ M ∈ boxTangent u v w I₀ I₁ (insert x I₂))
      ?_ (by simp) (fun _ _ _ _ h1 h2 => by rw [map_add]; exact add_mem h1 h2)
      (fun c _ _ h => by rw [map_smul]; exact Submodule.smul_mem _ c h) hM
    rintro _ ⟨h, rfl⟩
    refine ⟨Tensor.pure (u h) (v h) (Pi.single x 1), pure_mem_cpTangent_right u v w h _, ?_⟩
    rw [boxMask_pure]
    funext i j o
    have hm : mask (insert x I₂) (Pi.single x (1 : L)) = Pi.single x 1 := by
      funext o'
      by_cases ho : o' = x
      · subst ho
        simp [mask]
      · simp [mask, ho]
    rw [hm, hΦ]
    by_cases ho : o = x
    · subst ho
      simp [Tensor.pure, vecMulVec_apply]
    · simp [Tensor.pure, ho]
  · intro M
    funext i j o
    simp only [boxMask, transformLin_apply, Tensor.transform_apply, keep, Matrix.diagonal_apply,
      ite_mul, one_mul, zero_mul, hΦ]
    by_cases ho : o = x
    · subst ho
      simp [hx]
    · simp [ho]

end OpenTanuki.Additivity.ExplicitPair.StripBound
