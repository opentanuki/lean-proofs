import OpenTanuki.Tensor.Substitution
import OpenTanuki.Tensor.KroneckerTransform
import Mathlib.Tactic.LinearCombination

/-! Additivity of the tensor rank under direct sums. The rank of the direct sum `T ⊕ T'`, the
block-diagonal tensor with blocks `T` and `T'` in all three modes, is at most the sum of the
two ranks. Strassen asked whether equality always holds. It fails in general, but it holds
in every case proved here, over every field.

The direct sum is associative and commutative up to relabeling coordinates, and its rank
depends only on the two summands up to equivalence. A substitution in the second block of the
first mode removes as many terms from a decomposition of `T ⊕ T'` as the rank of the first
flattening of `T'`, and the tensor that remains still restricts to `T`. Hence the rank of
`T ⊕ T'` is at least the rank of `T` plus the rank of any flattening of `T'`, and the rank is
additive whenever the rank of `T'` equals the rank of one of its flattenings. This covers a
summand of rank one, the unit tensor, a concise summand whose rank equals one of its
dimensions, and every summand of rank at most two. Padding both summands with unit tensors
therefore raises their ranks by the sizes of the units and keeps the gap of the pair.

A summand of rank three with no flattening of rank three has, after cycling the modes and
compressing the first mode, exactly two first-mode slices. A substitution in one combination
of these slices removes one term, and a second substitution in the second mode removes two
more, because the combination is chosen so that the remaining slices have rank two. Hence
the rank is additive whenever one summand has rank at most three. -/

namespace OpenTanuki

open Finset Matrix

variable {m n k m' n' k' p q s p' q' s' : ℕ}

section Ring

variable {R : Type*} [CommRing R]

private theorem castAdd_ne_natAdd {a b : ℕ} (i : Fin a) (j : Fin b) :
    Fin.castAdd b i ≠ Fin.natAdd a j := by
  intro h
  have h' := congrArg Fin.val h
  have := i.isLt
  simp only [Fin.val_castAdd, Fin.val_natAdd] at h'
  omega

private theorem natAdd_ne_castAdd {a b : ℕ} (i : Fin a) (j : Fin b) :
    Fin.natAdd a j ≠ Fin.castAdd b i :=
  (castAdd_ne_natAdd i j).symm

/-- Case analysis on the three blocks of `Fin ((a + b) + c)`. -/
private theorem fin_cases_three {a b c : ℕ} {motive : Fin ((a + b) + c) → Prop}
    (h₁ : ∀ i, motive (Fin.castAdd c (Fin.castAdd b i)))
    (h₂ : ∀ i, motive (Fin.castAdd c (Fin.natAdd a i)))
    (h₃ : ∀ i, motive (Fin.natAdd (a + b) i)) (x : Fin ((a + b) + c)) : motive x :=
  Fin.addCases (motive := motive)
    (fun y => Fin.addCases (motive := fun y => motive (Fin.castAdd c y)) h₁ h₂ y) h₃ x

/-- Case analysis on the four blocks of `Fin ((a + b) + (c + d))`. -/
private theorem fin_cases_four {a b c d : ℕ} {motive : Fin ((a + b) + (c + d)) → Prop}
    (h₁ : ∀ i, motive (Fin.castAdd (c + d) (Fin.castAdd b i)))
    (h₂ : ∀ i, motive (Fin.castAdd (c + d) (Fin.natAdd a i)))
    (h₃ : ∀ i, motive (Fin.natAdd (a + b) (Fin.castAdd d i)))
    (h₄ : ∀ i, motive (Fin.natAdd (a + b) (Fin.natAdd c i))) (x : Fin ((a + b) + (c + d))) :
    motive x :=
  Fin.addCases (motive := motive)
    (fun y => Fin.addCases (motive := fun y => motive (Fin.castAdd (c + d) y)) h₁ h₂ y)
    (fun y => Fin.addCases (motive := fun y => motive (Fin.natAdd (a + b) y)) h₃ h₄ y) x

/-! Relabeling the blocks of a direct sum. -/

namespace Tensor

/-- Cycling the three modes commutes with the direct sum. -/
theorem directSum_cycle (T : Tensor m n k R) (T' : Tensor m' n' k' R) :
    (T.directSum T').cycle = T.cycle.directSum T'.cycle := by
  funext j o i
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    induction o using Fin.addCases <;> simp [cycle, directSum]

/-- Exchanging the two blocks of coordinates in every mode turns `T ⊕ T'` into `T' ⊕ T`. -/
theorem directSum_comm_reindex (T : Tensor m n k R) (T' : Tensor m' n' k' R) :
    (T.directSum T').reindex finAddFlip finAddFlip finAddFlip = T'.directSum T := by
  funext i j o
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    induction o using Fin.addCases <;> simp [reindex, directSum]

private theorem cast_castAdd_castAdd {a b c : ℕ} (i : Fin a) :
    Fin.cast (Nat.add_assoc a b c) (Fin.castAdd c (Fin.castAdd b i)) = Fin.castAdd (b + c) i :=
  Fin.ext (by simp)

private theorem cast_castAdd_natAdd {a b c : ℕ} (i : Fin b) :
    Fin.cast (Nat.add_assoc a b c) (Fin.castAdd c (Fin.natAdd a i)) =
      Fin.natAdd a (Fin.castAdd c i) :=
  Fin.ext (by simp)

private theorem cast_natAdd {a b c : ℕ} (i : Fin c) :
    Fin.cast (Nat.add_assoc a b c) (Fin.natAdd (a + b) i) = Fin.natAdd a (Fin.natAdd b i) :=
  Fin.ext (by simp [Nat.add_assoc])

/-- Regrouping the blocks of coordinates turns `T ⊕ (T' ⊕ T'')` into `(T ⊕ T') ⊕ T''`. -/
theorem directSum_assoc_reindex (T : Tensor m n k R) (T' : Tensor m' n' k' R)
    (T'' : Tensor p q s R) :
    (T.directSum (T'.directSum T'')).reindex (finCongr (Nat.add_assoc m m' p))
        (finCongr (Nat.add_assoc n n' q)) (finCongr (Nat.add_assoc k k' s)) =
      (T.directSum T').directSum T'' := by
  funext i j o
  induction i using fin_cases_three <;> induction j using fin_cases_three <;>
    induction o using fin_cases_three <;>
    simp [reindex, directSum, cast_castAdd_castAdd, cast_castAdd_natAdd, cast_natAdd]

/-- The coordinate map from four blocks of sizes `a`, `b`, `c`, `d` to the same blocks in the
order `a`, `c`, `b`, `d`. -/
def shuffleIndex (a b c d : ℕ) : Fin ((a + b) + (c + d)) → Fin ((a + c) + (b + d)) :=
  Fin.addCases (motive := fun _ => Fin ((a + c) + (b + d)))
    (Fin.addCases (motive := fun _ => Fin ((a + c) + (b + d)))
      (fun i => Fin.castAdd (b + d) (Fin.castAdd c i))
      (fun i => Fin.natAdd (a + c) (Fin.castAdd d i)))
    (Fin.addCases (motive := fun _ => Fin ((a + c) + (b + d)))
      (fun i => Fin.castAdd (b + d) (Fin.natAdd a i))
      (fun i => Fin.natAdd (a + c) (Fin.natAdd b i)))

/-- Exchanging the two middle blocks of coordinates in every mode turns
`(T ⊕ U) ⊕ (T' ⊕ U')` into `(T ⊕ T') ⊕ (U ⊕ U')`. -/
theorem directSum_shuffle_reindex (T : Tensor m n k R) (U : Tensor p q s R)
    (T' : Tensor m' n' k' R) (U' : Tensor p' q' s' R) :
    ((T.directSum U).directSum (T'.directSum U')).reindex (shuffleIndex m m' p p')
        (shuffleIndex n n' q q') (shuffleIndex k k' s s') =
      (T.directSum T').directSum (U.directSum U') := by
  funext i j o
  induction i using fin_cases_four <;> induction j using fin_cases_four <;>
    induction o using fin_cases_four <;> simp [reindex, directSum, shuffleIndex]

/-- The unit tensor of size `a + b` is the direct sum of the unit tensors of sizes `a`
and `b`. -/
theorem unit_add (a b : ℕ) :
    (unit (a + b) : Tensor (a + b) (a + b) (a + b) R) = (unit a).directSum (unit b) := by
  funext i j o
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    induction o using Fin.addCases <;>
    simp [unit, directSum, castAdd_ne_natAdd, natAdd_ne_castAdd, Fin.natAdd_inj]

end Tensor

/-- The direct sum `T ⊕ T'` and the direct sum `T' ⊕ T` have the same rank. -/
theorem tensorRank_directSum_comm (T : Tensor m n k R) (T' : Tensor m' n' k' R) :
    tensorRank (T'.directSum T) = tensorRank (T.directSum T') := by
  rw [← Tensor.directSum_comm_reindex, tensorRank_reindex_eq]

/-- The direct sums `(T ⊕ T') ⊕ T''` and `T ⊕ (T' ⊕ T'')` have the same rank. -/
theorem tensorRank_directSum_assoc (T : Tensor m n k R) (T' : Tensor m' n' k' R)
    (T'' : Tensor p q s R) :
    tensorRank ((T.directSum T').directSum T'') = tensorRank (T.directSum (T'.directSum T'')) := by
  rw [← Tensor.directSum_assoc_reindex, tensorRank_reindex_eq]

/-- For tensors `T`, `U`, `T'`, and `U'`, the direct sums `(T ⊕ U) ⊕ (T' ⊕ U')` and
`(T ⊕ T') ⊕ (U ⊕ U')` have the same rank. -/
theorem tensorRank_directSum_shuffle (T : Tensor m n k R) (U : Tensor p q s R)
    (T' : Tensor m' n' k' R) (U' : Tensor p' q' s' R) :
    tensorRank ((T.directSum U).directSum (T'.directSum U')) =
      tensorRank ((T.directSum T').directSum (U.directSum U')) := by
  apply le_antisymm
  · have h := tensorRank_reindex_le ((T.directSum T').directSum (U.directSum U'))
      (Tensor.shuffleIndex m p m' p') (Tensor.shuffleIndex n q n' q')
      (Tensor.shuffleIndex k s k' s')
    rwa [Tensor.directSum_shuffle_reindex] at h
  · have h := tensorRank_reindex_le ((T.directSum U).directSum (T'.directSum U'))
      (Tensor.shuffleIndex m m' p p') (Tensor.shuffleIndex n n' q q')
      (Tensor.shuffleIndex k k' s s')
    rwa [Tensor.directSum_shuffle_reindex] at h

/-! Linear maps on the two blocks of one mode. -/

/-- The block-diagonal matrix with blocks `A` and `A'`, the direct sum of the two linear
maps. -/
def directSumMatrix {a a' : ℕ} (A : Matrix (Fin a) (Fin m) R)
    (A' : Matrix (Fin a') (Fin m') R) : Matrix (Fin (a + a')) (Fin (m + m')) R :=
  fun i i' =>
    Fin.addCases (motive := fun _ => R)
      (fun i₁ => Fin.addCases (motive := fun _ => R) (fun i₁' => A i₁ i₁') (fun _ => 0) i')
      (fun i₂ => Fin.addCases (motive := fun _ => R) (fun _ => 0) (fun i₂' => A' i₂ i₂') i') i

section DirectSumMatrix

variable {a a' : ℕ} (A : Matrix (Fin a) (Fin m) R) (A' : Matrix (Fin a') (Fin m') R)

/-- A block-diagonal linear map on the first mode acts on a direct sum block by block. -/
theorem mapFirst_directSum (T : Tensor m n k R) (T' : Tensor m' n' k' R) :
    Tensor.mapFirst (directSumMatrix A A') (T.directSum T') =
      (Tensor.mapFirst A T).directSum (Tensor.mapFirst A' T') := by
  funext i j o
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    induction o using Fin.addCases <;>
    simp [Tensor.mapFirst, Fin.sum_univ_add, Tensor.directSum, directSumMatrix]

/-- A block-diagonal linear map on the second mode acts on a direct sum block by block. -/
theorem mapSecond_directSum (T : Tensor n m k R) (T' : Tensor n' m' k' R) :
    Tensor.mapSecond (directSumMatrix A A') (T.directSum T') =
      (Tensor.mapSecond A T).directSum (Tensor.mapSecond A' T') := by
  funext i j o
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    induction o using Fin.addCases <;>
    simp [Tensor.mapSecond, Fin.sum_univ_add, Tensor.directSum, directSumMatrix]

/-- A block-diagonal linear map on the third mode acts on a direct sum block by block. -/
theorem mapThird_directSum (T : Tensor n k m R) (T' : Tensor n' k' m' R) :
    Tensor.mapThird (directSumMatrix A A') (T.directSum T') =
      (Tensor.mapThird A T).directSum (Tensor.mapThird A' T') := by
  funext i j o
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    induction o using Fin.addCases <;>
    simp [Tensor.mapThird, Fin.sum_univ_add, Tensor.directSum, directSumMatrix]

end DirectSumMatrix

/-- Block-diagonal linear maps on the three modes act on a direct sum block by block. -/
theorem transform_directSum {p₁ q₁ s₁ p₁' q₁' s₁' : ℕ} (T : Tensor m n k R)
    (T' : Tensor m' n' k' R) (P : Matrix (Fin p₁) (Fin m) R) (Q : Matrix (Fin q₁) (Fin n) R)
    (S : Matrix (Fin s₁) (Fin k) R) (P' : Matrix (Fin p₁') (Fin m') R)
    (Q' : Matrix (Fin q₁') (Fin n') R) (S' : Matrix (Fin s₁') (Fin k') R) :
    (T.directSum T').transform (directSumMatrix P P') (directSumMatrix Q Q')
        (directSumMatrix S S') =
      (T.transform P Q S).directSum (T'.transform P' Q' S') := by
  simp only [Tensor.transform, mapThird_directSum, mapSecond_directSum, mapFirst_directSum]

/-- If `T₁` is a restriction of `T₂` and `T₁'` is a restriction of `T₂'`, then `T₁ ⊕ T₁'` is a
restriction of `T₂ ⊕ T₂'`. -/
theorem IsRestriction.directSum {T₁ : Tensor m n k R} {T₂ : Tensor p q s R}
    {T₁' : Tensor m' n' k' R} {T₂' : Tensor p' q' s' R} (h : IsRestriction T₁ T₂)
    (h' : IsRestriction T₁' T₂') : IsRestriction (T₁.directSum T₁') (T₂.directSum T₂') := by
  obtain ⟨P, Q, S, rfl⟩ := h
  obtain ⟨P', Q', S', rfl⟩ := h'
  exact ⟨directSumMatrix P P', directSumMatrix Q Q', directSumMatrix S S',
    (transform_directSum _ _ _ _ _ _ _ _).symm⟩

/-- Direct sums of equivalent tensors are equivalent. -/
theorem Equivalent.directSum {T₁ : Tensor m n k R} {T₂ : Tensor p q s R}
    {T₁' : Tensor m' n' k' R} {T₂' : Tensor p' q' s' R} (h : Equivalent T₁ T₂)
    (h' : Equivalent T₁' T₂') : Equivalent (T₁.directSum T₁') (T₂.directSum T₂') :=
  ⟨h.1.directSum h'.1, h.2.directSum h'.2⟩

/-- The rank of a direct sum depends only on the two summands up to equivalence. -/
theorem Equivalent.tensorRank_directSum {T₁ : Tensor m n k R} {T₂ : Tensor p q s R}
    {T₁' : Tensor m' n' k' R} {T₂' : Tensor p' q' s' R} (h : Equivalent T₁ T₂)
    (h' : Equivalent T₁' T₂') :
    tensorRank (T₁.directSum T₁') = tensorRank (T₂.directSum T₂') :=
  (h.directSum h').tensorRank_eq

/-- A linear map on the first mode does not raise the rank. -/
theorem tensorRank_mapFirst_le (P : Matrix (Fin m') (Fin m) R) (X : Tensor m n k R) :
    tensorRank (Tensor.mapFirst P X) ≤ tensorRank X := by
  simpa [Tensor.transform] using
    tensorRank_transform_le X P (1 : Matrix (Fin n) (Fin n) R) (1 : Matrix (Fin k) (Fin k) R)

/-- The first flattening of `P T` is the matrix product of `P` with the first flattening of
`T`. -/
theorem Tensor.flatFirst_mapFirst (P : Matrix (Fin m') (Fin m) R) (X : Tensor m n k R) :
    (Tensor.mapFirst P X).flatFirst = P * X.flatFirst := by
  ext i jo
  simp [Tensor.flatFirst, Tensor.mapFirst, Matrix.mul_apply]

end Ring

section Field

variable {F : Type*} [Field F]

/-! The substitution lemma for a block of one mode. -/

/-- Restricting the second and third modes is a column selection of the first flattening, so
it does not raise the rank of the flattening. -/
theorem rank_flatFirst_reindex_le {n₀ k₀ : ℕ} (X : Tensor m n k F) (g : Fin n₀ → Fin n)
    (h : Fin k₀ → Fin k) : (X.reindex id g h).flatFirst.rank ≤ X.flatFirst.rank := by
  have e : (X.reindex id g h).flatFirst = X.flatFirst.submatrix id (fun jo => (g jo.1, h jo.2)) :=
    rfl
  rw [e]
  exact Matrix.rank_submatrix_le _ _ _

/-- The substitution lemma for the second block of the first mode. Let `X` be a tensor whose
first mode is split into a first block of size `m` and a second block of size `m'`, and let
`ρ` be the rank of the first flattening of the second block of `X`. Then some linear map `P`
from the first mode onto the first block, equal to the identity on the first block, satisfies
`tensorRank (P X) + ρ ≤ tensorRank X`. -/
theorem exists_blockSubstitution (X : Tensor (m + m') n k F) :
    ∃ P : Matrix (Fin m) (Fin (m + m')) F,
      (∀ i i₁, P i (Fin.castAdd m' i₁) = if i = i₁ then 1 else 0) ∧
      tensorRank (Tensor.mapFirst P X) + (X.reindex (Fin.natAdd m) id id).flatFirst.rank ≤
        tensorRank X := by
  classical
  obtain ⟨D⟩ := hasDecomposition_tensorRank X
  set r := tensorRank X
  set ρ := (X.reindex (Fin.natAdd m) id id).flatFirst.rank
  -- the second-block parts of the first factors span the columns of the flattening
  let α : Fin r → Vec m' F := fun t i => D.a t (Fin.natAdd m i)
  have hρ : ρ ≤ Module.finrank F (Submodule.span F (Set.range α)) :=
    Submodule.finrank_mono (range_flatFirst_le_span (D.reindex (Fin.natAdd m) id id))
  obtain ⟨κ, ι, hι, hsp, hli⟩ := exists_linearIndependent' F α
  have : Finite κ := Finite.of_injective ι hι
  let _ := Fintype.ofFinite κ
  have hκ : Fintype.card κ = Module.finrank F (Submodule.span F (Set.range α)) := by
    rw [← finrank_span_eq_card hli, hsp]
  obtain ⟨e⟩ :=
    Function.Embedding.nonempty_of_card_le (α := Fin ρ) (β := κ) (by simpa [hκ] using hρ)
  let τ : Fin ρ → Fin r := ι ∘ e
  have hτ : Function.Injective τ := hι.comp e.injective
  have hliτ : LinearIndependent F (α ∘ τ) := hli.comp e e.injective
  -- the quotient by the selected first factors is injective on the first block
  let W := Submodule.span F (Set.range (D.a ∘ τ))
  let inl : Vec m F →ₗ[F] Vec (m + m') F :=
    { toFun := fun v => Fin.append v 0
      map_add' := fun v w => by
        funext i
        induction i using Fin.addCases <;> simp
      map_smul' := fun c v => by
        funext i
        induction i using Fin.addCases <;> simp }
  have hf : LinearMap.ker (W.mkQ ∘ₗ inl) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hv
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hv
    have hc₂ : ∑ j, c j • (α ∘ τ) j = 0 := by
      funext i
      have := congrFun hc (Fin.natAdd m i)
      simpa [inl, α, Finset.sum_apply] using this
    have hc₀ := Fintype.linearIndependent_iff.mp hliτ c hc₂
    funext i
    have := congrFun hc (Fin.castAdd m' i)
    simpa [inl, hc₀, Finset.sum_apply] using this.symm
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hf
  let φ := g ∘ₗ W.mkQ
  have hφ : ∀ v, φ (inl v) = v := fun v => LinearMap.congr_fun hg v
  refine ⟨LinearMap.toMatrix' φ, fun i i₁ => ?_, ?_⟩
  · have hsingle : (Pi.single (Fin.castAdd m' i₁) 1 : Vec (m + m') F) = inl (Pi.single i₁ 1) := by
      funext x
      induction x using Fin.addCases <;>
        simp [inl, Pi.single_apply, natAdd_ne_castAdd]
    have e₁ : LinearMap.toMatrix' φ i (Fin.castAdd m' i₁) =
        (LinearMap.toMatrix' φ *ᵥ Pi.single (Fin.castAdd m' i₁) 1) i := by
      rw [mulVec_single_one]
      rfl
    rw [e₁, LinearMap.toMatrix'_mulVec, hsingle, hφ, Pi.single_apply]
  · have hkill : ∀ j, LinearMap.toMatrix' φ *ᵥ D.a (τ j) = 0 := by
      intro j
      rw [LinearMap.toMatrix'_mulVec]
      simp only [φ, LinearMap.comp_apply, Submodule.mkQ_apply]
      have hmem : D.a (τ j) ∈ W := Submodule.subset_span ⟨j, rfl⟩
      rw [(Submodule.Quotient.mk_eq_zero W).mpr hmem, map_zero]
    have h := tensorRank_mapFirst_add_card_le D (LinearMap.toMatrix' φ)
    have himage : univ.image τ ⊆ univ.filter fun t => LinearMap.toMatrix' φ *ᵥ D.a t = 0 := by
      intro t ht
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkill j⟩
    have hcard := Finset.card_le_card himage
    rw [Finset.card_image_of_injective _ hτ, Finset.card_univ, Fintype.card_fin] at hcard
    omega

/-! Flattening lower bounds for direct sums. -/

/-- The rank of `T ⊕ T'` is at least the rank of `T` plus the rank of the first flattening of
`T'`. -/
theorem tensorRank_add_rank_flatFirst_le (T : Tensor m n k F) (T' : Tensor m' n' k' F) :
    tensorRank T + T'.flatFirst.rank ≤ tensorRank (T.directSum T') := by
  obtain ⟨P, hP, h⟩ := exists_blockSubstitution (T.directSum T')
  have h₁ : (Tensor.mapFirst P (T.directSum T')).reindex id (Fin.castAdd n') (Fin.castAdd k') =
      T := by
    funext i j o
    simp only [Tensor.reindex, Tensor.mapFirst, Fin.sum_univ_add, hP, id]
    simp [Tensor.directSum]
  have h₂ : ((T.directSum T').reindex (Fin.natAdd m) id id).reindex id (Fin.natAdd n)
      (Fin.natAdd k) = T' := by
    funext i j o
    simp [Tensor.reindex]
  have h₃ := tensorRank_reindex_le (Tensor.mapFirst P (T.directSum T')) id (Fin.castAdd n')
    (Fin.castAdd k')
  rw [h₁] at h₃
  have h₄ := rank_flatFirst_reindex_le ((T.directSum T').reindex (Fin.natAdd m) id id)
    (Fin.natAdd n) (Fin.natAdd k)
  rw [h₂] at h₄
  omega

/-- The rank of `T ⊕ T'` is at least the rank of `T` plus the rank of the second flattening of
`T'`. -/
theorem tensorRank_add_rank_flatSecond_le (T : Tensor m n k F) (T' : Tensor m' n' k' F) :
    tensorRank T + T'.flatSecond.rank ≤ tensorRank (T.directSum T') := by
  have h := tensorRank_add_rank_flatFirst_le T.cycle T'.cycle
  rw [tensorRank_cycle, ← Tensor.directSum_cycle, tensorRank_cycle] at h
  exact h

/-- The rank of `T ⊕ T'` is at least the rank of `T` plus the rank of the third flattening of
`T'`. -/
theorem tensorRank_add_rank_flatThird_le (T : Tensor m n k F) (T' : Tensor m' n' k' F) :
    tensorRank T + T'.flatThird.rank ≤ tensorRank (T.directSum T') := by
  have h := tensorRank_add_rank_flatFirst_le T.cycle.cycle T'.cycle.cycle
  rw [tensorRank_cycle, tensorRank_cycle, ← Tensor.directSum_cycle, ← Tensor.directSum_cycle,
    tensorRank_cycle, tensorRank_cycle] at h
  exact h

/-- Let `T'` be a tensor whose rank equals the rank of one of its three flattenings. Then the
rank of `T ⊕ T'` is the rank of `T` plus the rank of `T'`, for every tensor `T`. -/
theorem tensorRank_directSum_of_rank_flat (T : Tensor m n k F) {T' : Tensor m' n' k' F}
    (h : T'.flatFirst.rank = tensorRank T' ∨ T'.flatSecond.rank = tensorRank T' ∨
      T'.flatThird.rank = tensorRank T') :
    tensorRank (T.directSum T') = tensorRank T + tensorRank T' := by
  apply le_antisymm (tensorRank_directSum_le T T')
  have h₁ := tensorRank_add_rank_flatFirst_le T T'
  have h₂ := tensorRank_add_rank_flatSecond_le T T'
  have h₃ := tensorRank_add_rank_flatThird_le T T'
  omega

/-- Let `T'` be a tensor of format `m' × n' × k'` that is concise and whose rank equals `m'`,
`n'`, or `k'`. Then the rank of `T ⊕ T'` is the rank of `T` plus the rank of `T'`, for every
tensor `T`. -/
theorem tensorRank_directSum_of_isConcise (T : Tensor m n k F) {T' : Tensor m' n' k' F}
    (hc : IsConcise T') (h : tensorRank T' = m' ∨ tensorRank T' = n' ∨ tensorRank T' = k') :
    tensorRank (T.directSum T') = tensorRank T + tensorRank T' := by
  obtain ⟨h₁, h₂, h₃⟩ := hc
  apply tensorRank_directSum_of_rank_flat T
  omega

/-! A summand of rank one and the unit tensor. -/

/-- A nonzero tensor has a first flattening of rank at least one. -/
theorem one_le_rank_flatFirst {T : Tensor m n k F} (h : T ≠ 0) : 1 ≤ T.flatFirst.rank := by
  obtain ⟨i, j, o, hijo⟩ : ∃ i j o, T i j o ≠ 0 := by
    by_contra! H
    exact h (funext fun i => funext fun j => funext fun o => H i j o)
  apply le_rank_of_det_submatrix_ne_zero _ (fun _ : Fin 1 => i) (fun _ => (j, o))
  simpa [Matrix.det_fin_one, Tensor.flatFirst] using hijo

/-- Let `E` be a tensor of rank one. Then the rank of `T ⊕ E` is the rank of `T` plus one, for
every tensor `T` over every field. -/
theorem tensorRank_directSum_of_tensorRank_eq_one (T : Tensor m n k F)
    {E : Tensor m' n' k' F} (hE : tensorRank E = 1) :
    tensorRank (T.directSum E) = tensorRank T + 1 := by
  have hne : E ≠ 0 := by
    rintro rfl
    simp at hE
  have h₁ := one_le_rank_flatFirst hne
  have h₂ := rank_flatFirst_le E
  rw [← hE]
  exact tensorRank_directSum_of_rank_flat T (Or.inl (by omega))

/-- Let `u`, `v`, and `w` be vectors whose pure tensor `u ⊗ v ⊗ w` is nonzero. Then the rank of
`T ⊕ (u ⊗ v ⊗ w)` is the rank of `T` plus one, for every tensor `T` over every field. -/
theorem tensorRank_directSum_pure (T : Tensor m n k F) {u : Vec m' F} {v : Vec n' F}
    {w : Vec k' F} (h : Tensor.pure u v w ≠ 0) :
    tensorRank (T.directSum (Tensor.pure u v w)) = tensorRank T + 1 := by
  apply tensorRank_directSum_of_tensorRank_eq_one T
  apply le_antisymm (tensorRank_pure_le_one u v w)
  rw [Nat.one_le_iff_ne_zero, Ne, tensorRank_eq_zero_iff]
  exact h

/-- The first flattening of the unit tensor of size `a` has rank `a`. -/
theorem rank_flatFirst_unit (a : ℕ) : (Tensor.unit a : Tensor a a a F).flatFirst.rank = a := by
  apply le_antisymm ((Matrix.rank_le_card_height _).trans (Fintype.card_fin a).le)
  apply le_rank_of_mul_submatrix_eq_one _ id (fun i => (i, i)) 1
  rw [Matrix.mul_one]
  ext i j
  simp [Tensor.flatFirst, Tensor.unit, Matrix.one_apply]

/-- Let `a` be a natural number, and write `⟨a⟩` for the unit tensor of size `a`. Then the rank
of `T ⊕ ⟨a⟩` is the rank of `T` plus `a`, for every tensor `T` over every field. -/
theorem tensorRank_directSum_unit (T : Tensor m n k F) (a : ℕ) :
    tensorRank (T.directSum (Tensor.unit a)) = tensorRank T + a := by
  have h := tensorRank_directSum_of_rank_flat T (T' := (Tensor.unit a : Tensor a a a F))
    (Or.inl (by rw [rank_flatFirst_unit, tensorRank_unit]))
  rwa [tensorRank_unit] at h

/-- Let `a` and `b` be natural numbers, and write `⟨a⟩` for the unit tensor of size `a`. Then
the rank of `(T ⊕ ⟨a⟩) ⊕ (T' ⊕ ⟨b⟩)` is the rank of `T ⊕ T'` plus `a + b`. -/
theorem tensorRank_directSum_unit_directSum_unit (T : Tensor m n k F) (T' : Tensor m' n' k' F)
    (a b : ℕ) :
    tensorRank ((T.directSum (Tensor.unit a)).directSum (T'.directSum (Tensor.unit b))) =
      tensorRank (T.directSum T') + (a + b) := by
  rw [tensorRank_directSum_shuffle, ← Tensor.unit_add, tensorRank_directSum_unit]

/-- Padding keeps the gap. Write `⟨a⟩` for the unit tensor of size `a`, and let `g` be a natural
number such that the rank of `T ⊕ T'` plus `g` is the rank of `T` plus the rank of `T'`. Then
the padded summands `T ⊕ ⟨a⟩` and `T' ⊕ ⟨b⟩` have ranks raised by `a` and `b`, and the rank of
their direct sum plus `g` is again the sum of their ranks. -/
theorem tensorRank_directSum_unit_gap (T : Tensor m n k F) (T' : Tensor m' n' k' F) (a b g : ℕ)
    (h : tensorRank (T.directSum T') + g = tensorRank T + tensorRank T') :
    tensorRank (T.directSum (Tensor.unit a)) = tensorRank T + a ∧
      tensorRank (T'.directSum (Tensor.unit b)) = tensorRank T' + b ∧
      tensorRank ((T.directSum (Tensor.unit a)).directSum (T'.directSum (Tensor.unit b))) + g =
        tensorRank (T.directSum (Tensor.unit a)) + tensorRank (T'.directSum (Tensor.unit b)) := by
  refine ⟨tensorRank_directSum_unit T a, tensorRank_directSum_unit T' b, ?_⟩
  rw [tensorRank_directSum_unit_directSum_unit, tensorRank_directSum_unit,
    tensorRank_directSum_unit]
  omega

/-- Padding keeps the gap, stated with the gap as a difference. Write `⟨a⟩` for the unit tensor
of size `a`. Then the sum of the ranks of `T ⊕ ⟨a⟩` and `T' ⊕ ⟨b⟩` minus the rank of their
direct sum equals the sum of the ranks of `T` and `T'` minus the rank of `T ⊕ T'`. -/
theorem tensorRank_directSum_unit_gap_eq (T : Tensor m n k F) (T' : Tensor m' n' k' F)
    (a b : ℕ) :
    tensorRank (T.directSum (Tensor.unit a)) + tensorRank (T'.directSum (Tensor.unit b)) -
        tensorRank ((T.directSum (Tensor.unit a)).directSum (T'.directSum (Tensor.unit b))) =
      tensorRank T + tensorRank T' - tensorRank (T.directSum T') := by
  rw [tensorRank_directSum_unit_directSum_unit, tensorRank_directSum_unit,
    tensorRank_directSum_unit]
  omega

/-- Padding keeps a failure of additivity. Write `⟨a⟩` for the unit tensor of size `a`. If the
rank of `T ⊕ T'` is less than the rank of `T` plus the rank of `T'`, then the rank of
`(T ⊕ ⟨a⟩) ⊕ (T' ⊕ ⟨b⟩)` is less than the rank of `T ⊕ ⟨a⟩` plus the rank of `T' ⊕ ⟨b⟩`. -/
theorem tensorRank_directSum_unit_lt (T : Tensor m n k F) (T' : Tensor m' n' k' F) (a b : ℕ)
    (h : tensorRank (T.directSum T') < tensorRank T + tensorRank T') :
    tensorRank ((T.directSum (Tensor.unit a)).directSum (T'.directSum (Tensor.unit b))) <
      tensorRank (T.directSum (Tensor.unit a)) + tensorRank (T'.directSum (Tensor.unit b)) := by
  rw [tensorRank_directSum_unit_directSum_unit, tensorRank_directSum_unit,
    tensorRank_directSum_unit]
  omega

/-! Summands of rank at most two. -/

/-- A matrix of rank at most one is an outer product `u vᵀ`. -/
theorem exists_eq_mul_of_rank_le_one {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ F) (h : A.rank ≤ 1) : ∃ (u : ι → F) (v : κ → F), ∀ i j, A i j = u i * v j := by
  unfold Matrix.rank at h
  obtain ⟨u, hu⟩ := finrank_le_one_iff.mp h
  choose c hc using fun j => hu ⟨A *ᵥ Pi.single j 1, Pi.single j 1, rfl⟩
  refine ⟨(u : ι → F), c, fun i j => ?_⟩
  have e := congrArg (fun x : LinearMap.range A.mulVecLin => (x : ι → F) i) (hc j)
  simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, mulVec_single_one,
    Matrix.col_apply] at e
  rw [← e, mul_comm]

/-- A tensor whose first and second flattenings have rank at most one has tensor rank at most
one. -/
theorem tensorRank_le_one_of_rank_flat_le_one {T : Tensor m n k F} (h₁ : T.flatFirst.rank ≤ 1)
    (h₂ : T.flatSecond.rank ≤ 1) : tensorRank T ≤ 1 := by
  obtain ⟨a, M, hM⟩ := exists_eq_mul_of_rank_le_one _ h₁
  obtain ⟨b, N, hN⟩ := exists_eq_mul_of_rank_le_one _ h₂
  simp only [Tensor.flatFirst, Tensor.flatSecond, Tensor.cycle] at hM hN
  by_cases ha : a = 0
  · have hT : T = 0 := by
      funext i j o
      simpa [ha] using hM i (j, o)
    rw [hT, tensorRank_zero]
    exact zero_le_one
  · obtain ⟨i₀, hi₀⟩ : ∃ i, a i ≠ 0 := by
      by_contra! H
      exact ha (funext H)
    have hT : T = Tensor.pure a b (fun o => N (o, i₀) / a i₀) := by
      funext i j o
      have e₁ := hM i (j, o)
      have e₂ := hM i₀ (j, o)
      have e₃ := hN j (o, i₀)
      have hMjo : M (j, o) = b j * N (o, i₀) / a i₀ := by
        rw [eq_div_iff hi₀]
        linear_combination e₃ - e₂
      simp only [Tensor.pure]
      rw [e₁, hMjo]
      ring
    rw [hT]
    exact tensorRank_pure_le_one _ _ _

/-- Let `T'` be a tensor of rank at most two. Then the rank of `T ⊕ T'` is the rank of `T` plus
the rank of `T'`, for every tensor `T` over every field. -/
theorem tensorRank_directSum_of_tensorRank_le_two (T : Tensor m n k F) {T' : Tensor m' n' k' F}
    (h : tensorRank T' ≤ 2) : tensorRank (T.directSum T') = tensorRank T + tensorRank T' := by
  apply tensorRank_directSum_of_rank_flat T
  have f₁ := rank_flatFirst_le T'
  have f₂ := rank_flatSecond_le T'
  rcases Nat.lt_or_ge (tensorRank T') 2 with hlt | hge
  · rcases Nat.eq_zero_or_pos (tensorRank T') with h₀ | hpos
    · left
      omega
    · have hne : T' ≠ 0 := by
        rintro rfl
        simp at hpos
      have := one_le_rank_flatFirst hne
      left
      omega
  · rcases le_or_gt T'.flatFirst.rank 1 with l₁ | l₁
    · rcases le_or_gt T'.flatSecond.rank 1 with l₂ | l₂
      · have := tensorRank_le_one_of_rank_flat_le_one l₁ l₂
        omega
      · right; left
        omega
    · left
      omega

/-! Summands of rank three. -/

/-- One substitution in a first-mode slice. Let `X` be a tensor, let `β` be a vector of
coefficients, and let `X(β)` be the combination `∑ i, β i • X i` of the first-mode slices,
assumed nonzero. Then some vector `w` with `β · w = 1` satisfies
`tensorRank (X - w ⊗ X(β)) + 1 ≤ tensorRank X`. -/
theorem exists_sliceSubstitution {M : ℕ} (X : Tensor M n k F) (β : Vec M F)
    (hβ : (fun j o => ∑ i, β i * X i j o : Matrix (Fin n) (Fin k) F) ≠ 0) :
    ∃ w : Vec M F, dot β w = 1 ∧
      tensorRank (fun i j o => X i j o - w i * ∑ i', β i' * X i' j o : Tensor M n k F) + 1 ≤
        tensorRank X := by
  classical
  obtain ⟨D⟩ := hasDecomposition_tensorRank X
  have hC : ∀ j o, ∑ i, β i * X i j o = ∑ t, dot β (D.a t) * D.b t j * D.c t o := by
    intro j o
    simp only [D.coefficients, dot, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨t₀, ht₀⟩ : ∃ t, dot β (D.a t) ≠ 0 := by
    by_contra! H
    apply hβ
    funext j o
    rw [hC]
    simp [H]
  set c := dot β (D.a t₀)
  let w : Vec M F := c⁻¹ • D.a t₀
  let P : Matrix (Fin M) (Fin M) F := fun i i' => (if i = i' then 1 else 0) - w i * β i'
  refine ⟨w, ?_, ?_⟩
  · simp only [w, dot_smul_right]
    exact inv_mul_cancel₀ ht₀
  · have hP : Tensor.mapFirst P X = fun i j o => X i j o - w i * ∑ i', β i' * X i' j o := by
      funext i j o
      simp only [Tensor.mapFirst, P, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i' _ => by ring
    have hkill : P *ᵥ D.a t₀ = 0 := by
      funext i
      have hs : ∑ x, w i * β x * D.a t₀ x = w i * c := by
        simp only [c, dot, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      simp only [Matrix.mulVec, dotProduct, P, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.zero_apply, hs]
      simp only [w, Pi.smul_apply, smul_eq_mul]
      rw [mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ ht₀, mul_one, sub_self]
    have h := tensorRank_mapFirst_add_card_le D P
    rw [hP] at h
    have hcard : 1 ≤ (univ.filter fun t => P *ᵥ D.a t = 0).card :=
      Finset.card_pos.mpr ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkill⟩⟩
    omega

/-- The substitution of `exists_sliceSubstitution` with the slice taken in the second summand
of a direct sum. -/
private theorem exists_directSum_sliceSubstitution (T : Tensor m n k F)
    (T' : Tensor m' n' k' F) (β : Vec m' F)
    (hβ : (fun j o => ∑ i, β i * T' i j o : Matrix (Fin n') (Fin k') F) ≠ 0) :
    ∃ w : Vec (m + m') F, dot β (fun i => w (Fin.natAdd m i)) = 1 ∧
      tensorRank (fun i j o => T.directSum T' i j o -
          w i * ∑ i₂, β i₂ * T.directSum T' (Fin.natAdd m i₂) j o :
          Tensor (m + m') (n + n') (k + k') F) + 1 ≤ tensorRank (T.directSum T') := by
  let βh : Vec (m + m') F := Fin.append 0 β
  have hsum : ∀ Y : Vec (m + m') F, ∑ i, βh i * Y i = ∑ i₂, β i₂ * Y (Fin.natAdd m i₂) := by
    intro Y
    simp [βh, Fin.sum_univ_add]
  have hβh : (fun j o => ∑ i, βh i * T.directSum T' i j o :
      Matrix (Fin (n + n')) (Fin (k + k')) F) ≠ 0 := by
    intro h₀
    apply hβ
    funext j o
    have := congrFun (congrFun h₀ (Fin.natAdd n j)) (Fin.natAdd k o)
    simpa [hsum] using this
  obtain ⟨w, hw, hr⟩ := exists_sliceSubstitution (T.directSum T') βh hβh
  refine ⟨w, ?_, ?_⟩
  · rw [← hw]
    simp only [dot, hsum]
  · simpa only [hsum] using hr

/-- The second substitution, in the second block of the second mode, applied after the first
one. -/
private theorem le_tensorRank_directSum_sub (T : Tensor m n k F) (T' : Tensor m' n' k' F)
    (w : Vec (m + m') F) (β : Vec m' F) :
    tensorRank T + (Tensor.flatSecond (fun i j o =>
        T' i j o - w (Fin.natAdd m i) * ∑ i₂, β i₂ * T' i₂ j o : Tensor m' n' k' F)).rank ≤
      tensorRank (fun i j o => T.directSum T' i j o -
        w i * ∑ i₂, β i₂ * T.directSum T' (Fin.natAdd m i₂) j o :
        Tensor (m + m') (n + n') (k + k') F) := by
  set X : Tensor (m + m') (n + n') (k + k') F := fun i j o => T.directSum T' i j o -
    w i * ∑ i₂, β i₂ * T.directSum T' (Fin.natAdd m i₂) j o with hX
  obtain ⟨P, hP, h⟩ := exists_blockSubstitution X.cycle
  have h₁ : (Tensor.mapFirst P X.cycle).reindex id (Fin.castAdd k') (Fin.castAdd m') = T.cycle := by
    funext j o i
    simp only [Tensor.reindex, Tensor.mapFirst, Fin.sum_univ_add, hP, Tensor.cycle, hX, id]
    simp [Tensor.directSum]
  have h₂ : (X.cycle.reindex (Fin.natAdd n) id id).reindex id (Fin.natAdd k) (Fin.natAdd m) =
      Tensor.cycle (fun i j o => T' i j o - w (Fin.natAdd m i) * ∑ i₂, β i₂ * T' i₂ j o :
        Tensor m' n' k' F) := by
    funext j o i
    simp [Tensor.reindex, Tensor.cycle, hX]
  have h₃ := tensorRank_reindex_le (Tensor.mapFirst P X.cycle) id (Fin.castAdd k') (Fin.castAdd m')
  rw [h₁, tensorRank_cycle] at h₃
  have h₄ : (Tensor.flatSecond (fun i j o =>
      T' i j o - w (Fin.natAdd m i) * ∑ i₂, β i₂ * T' i₂ j o : Tensor m' n' k' F)).rank ≤
        (X.cycle.reindex (Fin.natAdd n) id id).flatFirst.rank := by
    have := rank_flatFirst_reindex_le (X.cycle.reindex (Fin.natAdd n) id id) (Fin.natAdd k)
      (Fin.natAdd m)
    rw [h₂] at this
    exact this
  rw [tensorRank_cycle] at h
  omega

/-- Two substitutions in a direct sum. Let `T'` be a tensor, let `β` be a vector of
coefficients with nonzero slice combination `T'(β) = ∑ i, β i • T' i`, and let `ρ` be a
natural number. Suppose that for every vector `w` with `β · w = 1`, the second flattening of
`T' - w ⊗ T'(β)` has rank at least `ρ`. Then the rank of `T ⊕ T'` is at least the rank of `T`
plus `ρ + 1`, for every tensor `T`. -/
theorem tensorRank_add_le_directSum_of_slice (T : Tensor m n k F) (T' : Tensor m' n' k' F)
    (β : Vec m' F) (hβ : (fun j o => ∑ i, β i * T' i j o : Matrix (Fin n') (Fin k') F) ≠ 0)
    {ρ : ℕ} (hρ : ∀ w : Vec m' F, dot β w = 1 →
      ρ ≤ (Tensor.flatSecond (fun i j o => T' i j o - w i * ∑ i₂, β i₂ * T' i₂ j o :
        Tensor m' n' k' F)).rank) :
    tensorRank T + (ρ + 1) ≤ tensorRank (T.directSum T') := by
  obtain ⟨w, hw, h₁⟩ := exists_directSum_sliceSubstitution T T' β hβ
  have h₂ := le_tensorRank_directSum_sub T T' w β
  have h₃ : ρ ≤ (Tensor.flatSecond (fun i j o =>
      T' i j o - w (Fin.natAdd m i) * ∑ i₂, β i₂ * T' i₂ j o : Tensor m' n' k' F)).rank :=
    hρ _ hw
  omega

private theorem exists_dot_eq_one {β : Vec m F} (hβ : β ≠ 0) : ∃ w : Vec m F, dot β w = 1 := by
  obtain ⟨i, hi⟩ : ∃ i, β i ≠ 0 := by
    by_contra! H
    exact hβ (funext H)
  refine ⟨(β i)⁻¹ • Pi.single i 1, ?_⟩
  rw [dot_smul_right, dot_single, inv_mul_cancel₀ hi]

/-- The case of a first mode of size two. Let `T'` be a tensor of format `2 × n' × k'` whose two
first-mode slices are linearly independent and whose rank is at least three. Then the rank of
`T ⊕ T'` is at least the rank of `T` plus three. -/
private theorem tensorRank_add_three_le_of_two (T : Tensor m n k F) {T' : Tensor 2 n' k' F}
    (hflat : T'.flatFirst.rank = 2) (h₃ : 3 ≤ tensorRank T') :
    tensorRank T + 3 ≤ tensorRank (T.directSum T') := by
  -- `T' - w ⊗ T'(β)` is the pure product of `(β 1, -β 0)` and the slice combination of
  -- `(w 1, -w 0)`
  have key : ∀ β w : Vec 2 F, dot β w = 1 → ∀ i j o,
      T' i j o - w i * ∑ i₂, β i₂ * T' i₂ j o =
        (![β 1, -β 0] : Vec 2 F) i * ∑ i₂, (![w 1, -w 0] : Vec 2 F) i₂ * T' i₂ j o := by
    intro β w h i j o
    simp only [dot, Fin.sum_univ_two] at h
    fin_cases i
    · simp [Fin.sum_univ_two]
      linear_combination (-T' 0 j o) * h
    · simp [Fin.sum_univ_two]
      linear_combination (-T' 1 j o) * h
  have hne : ∀ β : Vec 2 F, β ≠ 0 → (![β 1, -β 0] : Vec 2 F) ≠ 0 := by
    intro β hβ h
    apply hβ
    funext i
    fin_cases i
    · have := congrFun h 1
      simpa using this
    · have := congrFun h 0
      simpa using this
  have hne' : ∀ β w : Vec 2 F, dot β w = 1 → (![w 1, -w 0] : Vec 2 F) ≠ 0 := by
    intro β w h h₀
    have e₀ := congrFun h₀ 0
    have e₁ := congrFun h₀ 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, neg_eq_zero] at e₀ e₁
    simp [dot, Fin.sum_univ_two, e₀, e₁] at h
  -- choose the slice combination to substitute
  obtain ⟨β, hβ₀, hβM, hgood⟩ : ∃ β : Vec 2 F, β ≠ 0 ∧
      (fun j o => ∑ i, β i * T' i j o : Matrix (Fin n') (Fin k') F) ≠ 0 ∧
      ∀ w : Vec 2 F, dot β w = 1 → ∀ (u : Vec n' F) (v : Vec k' F),
        (∀ j o, ∑ i, (![w 1, -w 0] : Vec 2 F) i * T' i j o = u j * v o) → False := by
    by_cases hex : ∃ γ : Vec 2 F, γ ≠ 0 ∧ ∃ (u : Vec n' F) (v : Vec k' F),
        ∀ j o, ∑ i, γ i * T' i j o = u j * v o
    · -- a nonzero slice combination of rank at most one
      obtain ⟨γ, hγ, u₀, v₀, huv₀⟩ := hex
      refine ⟨γ, hγ, ?_, ?_⟩
      · intro h₀
        obtain ⟨w, hw⟩ := exists_dot_eq_one hγ
        have hT : ∀ i j o, T' i j o =
            (![γ 1, -γ 0] : Vec 2 F) i * ∑ i₂, (![w 1, -w 0] : Vec 2 F) i₂ * T' i₂ j o := by
          intro i j o
          have e := key γ w hw i j o
          have e₀ : ∑ i, γ i * T' i j o = 0 := by simpa using congrFun (congrFun h₀ j) o
          rwa [e₀, mul_zero, sub_zero] at e
        have hle : T'.flatFirst.rank ≤ 1 := by
          have e : T'.flatFirst = Matrix.vecMulVec (![γ 1, -γ 0] : Vec 2 F)
              (fun jo => ∑ i₂, (![w 1, -w 0] : Vec 2 F) i₂ * T' i₂ jo.1 jo.2) := by
            ext i jo
            simp only [Tensor.flatFirst, Matrix.vecMulVec_apply]
            exact hT i jo.1 jo.2
          rw [e]
          exact Matrix.rank_vecMulVec_le _ _
        omega
      · intro w hw u v huv
        have hT : T' = Tensor.pure w u₀ v₀ + Tensor.pure (![γ 1, -γ 0] : Vec 2 F) u v := by
          funext i j o
          have e := key γ w hw i j o
          rw [huv₀, huv] at e
          simp only [Pi.add_apply, Tensor.pure]
          linear_combination e
        have hle : tensorRank T' ≤ 2 := by
          rw [hT]
          exact (tensorRank_add_le _ _).trans
            (Nat.add_le_add (tensorRank_pure_le_one _ _ _) (tensorRank_pure_le_one _ _ _))
        omega
    · -- every nonzero slice combination has rank at least two
      push Not at hex
      have h10 : (![1, 0] : Vec 2 F) ≠ 0 := by
        intro h
        have := congrFun h 0
        simp at this
      refine ⟨![1, 0], h10, ?_, ?_⟩
      · intro h₀
        obtain ⟨j, o, hjo⟩ := hex _ h10 0 0
        apply hjo
        have := congrFun (congrFun h₀ j) o
        simpa using this
      · intro w hw u v huv
        obtain ⟨j, o, hjo⟩ := hex _ (hne' _ w hw) u v
        exact hjo (huv j o)
  -- the second flattening after the first substitution has rank at least two
  have hρ : ∀ w : Vec 2 F, dot β w = 1 →
      2 ≤ (Tensor.flatSecond (fun i j o => T' i j o - w i * ∑ i₂, β i₂ * T' i₂ j o :
        Tensor 2 n' k' F)).rank := by
    intro w hw
    by_contra hlt
    push Not at hlt
    obtain ⟨b, Q, hQ⟩ := exists_eq_mul_of_rank_le_one _ (Nat.lt_succ_iff.mp hlt)
    obtain ⟨i₀, hi₀⟩ : ∃ i, (![β 1, -β 0] : Vec 2 F) i ≠ 0 := by
      by_contra! H
      exact hne β hβ₀ (funext H)
    apply hgood w hw b (fun o => Q (o, i₀) / (![β 1, -β 0] : Vec 2 F) i₀)
    intro j o
    have e₁ := key β w hw i₀ j o
    have e₂ := hQ j (o, i₀)
    simp only [Tensor.flatSecond, Tensor.flatFirst, Tensor.cycle] at e₂
    rw [e₁] at e₂
    rw [← mul_div_assoc, eq_div_iff hi₀]
    linear_combination e₂
  have := tensorRank_add_le_directSum_of_slice T T' β hβM hρ
  omega

/-- A tensor whose first flattening has rank `ρ` is the image of a tensor with first mode of size
`ρ` under a linear map on the first mode, and conversely. -/
theorem exists_compress_first (T' : Tensor m' n' k' F) {ρ : ℕ} (hρ : T'.flatFirst.rank = ρ) :
    ∃ (T'' : Tensor ρ n' k' F) (U : Matrix (Fin m') (Fin ρ) F) (V : Matrix (Fin ρ) (Fin m') F),
      Tensor.mapFirst U T'' = T' ∧ Tensor.mapFirst V T' = T'' := by
  classical
  let A := T'.flatFirst
  let Rg := LinearMap.range A.mulVecLin
  have hRg : Module.finrank F Rg = ρ := hρ
  let b : Module.Basis (Fin ρ) F Rg := Module.finBasisOfFinrankEq F Rg hRg
  let col : Fin n' → Fin k' → Rg := fun j o => ⟨A *ᵥ Pi.single (j, o) 1, Pi.single (j, o) 1, rfl⟩
  let T'' : Tensor ρ n' k' F := fun l j o => b.repr (col j o) l
  let U : Matrix (Fin m') (Fin ρ) F := fun i l => (b l : Vec m' F) i
  have hU : Tensor.mapFirst U T'' = T' := by
    funext i j o
    have e := congrArg (fun x : Rg => (x : Vec m' F) i) (b.sum_repr (col j o))
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at e
    have hcol : ((col j o : Rg) : Vec m' F) i = T' i j o := by
      simp [col, A, Tensor.flatFirst]
    simp only [Tensor.mapFirst, U, T'']
    rw [← hcol, ← e]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hli : LinearIndependent F (fun l => (b l : Vec m' F)) :=
    b.linearIndependent.map' Rg.subtype (Submodule.ker_subtype Rg)
  have hinj : LinearMap.ker (Matrix.toLin' U) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have hsum : ∑ l, c l • (b l : Vec m' F) = 0 := by
      rw [← hc, Matrix.toLin'_apply]
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, U]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    funext l
    exact Fintype.linearIndependent_iff.mp hli c hsum l
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' U) hinj
  have hVU : LinearMap.toMatrix' g * U = 1 := by
    have := congrArg LinearMap.toMatrix' hg
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at this
  refine ⟨T'', U, LinearMap.toMatrix' g, hU, ?_⟩
  rw [← hU, Tensor.mapFirst_mapFirst, hVU, Tensor.mapFirst_one]

/-- A tensor of rank at least three whose first flattening has rank two adds at least three to
the rank of a direct sum. -/
private theorem tensorRank_add_three_le_of_rank_flatFirst_eq_two (T : Tensor m n k F)
    {T' : Tensor m' n' k' F} (h₂ : T'.flatFirst.rank = 2) (h₃ : 3 ≤ tensorRank T') :
    tensorRank T + 3 ≤ tensorRank (T.directSum T') := by
  obtain ⟨T'', U, V, hU, hV⟩ := exists_compress_first T' h₂
  have hflat : T''.flatFirst.rank = 2 := by
    apply le_antisymm ((Matrix.rank_le_card_height _).trans (Fintype.card_fin 2).le)
    have := Matrix.rank_mul_le_right U T''.flatFirst
    rw [← Tensor.flatFirst_mapFirst, hU, h₂] at this
    exact this
  have h₃' : 3 ≤ tensorRank T'' := by
    have := tensorRank_mapFirst_le U T''
    rw [hU] at this
    omega
  have hcore := tensorRank_add_three_le_of_two T hflat h₃'
  have e : T.directSum T'' = Tensor.mapFirst (directSumMatrix 1 V) (T.directSum T') := by
    rw [mapFirst_directSum, Tensor.mapFirst_one, hV]
  have hle := tensorRank_mapFirst_le (directSumMatrix (1 : Matrix (Fin m) (Fin m) F) V)
    (T.directSum T')
  rw [← e] at hle
  omega

/-- Let `T'` be a tensor of rank at most three. Then the rank of `T ⊕ T'` is the rank of `T`
plus the rank of `T'`, for every tensor `T` over every field. -/
theorem tensorRank_directSum_of_tensorRank_le_three (T : Tensor m n k F)
    {T' : Tensor m' n' k' F} (h : tensorRank T' ≤ 3) :
    tensorRank (T.directSum T') = tensorRank T + tensorRank T' := by
  rcases Nat.lt_or_ge (tensorRank T') 3 with hlt | hge
  · exact tensorRank_directSum_of_tensorRank_le_two T (by omega)
  have hR : tensorRank T' = 3 := le_antisymm h hge
  apply le_antisymm (tensorRank_directSum_le T T')
  rw [hR]
  have f₁ := rank_flatFirst_le T'
  have f₂ := rank_flatSecond_le T'
  have k₁ := tensorRank_add_rank_flatFirst_le T T'
  have k₂ := tensorRank_add_rank_flatSecond_le T T'
  rcases le_or_gt T'.flatFirst.rank 1 with l₁ | l₁
  · rcases le_or_gt T'.flatSecond.rank 1 with l₂ | l₂
    · have := tensorRank_le_one_of_rank_flat_le_one l₁ l₂
      omega
    · by_cases e₂ : T'.flatSecond.rank = 3
      · omega
      have hc := tensorRank_add_three_le_of_rank_flatFirst_eq_two T.cycle (T' := T'.cycle)
        (show T'.flatSecond.rank = 2 by omega) (by rw [tensorRank_cycle]; omega)
      rwa [tensorRank_cycle, ← Tensor.directSum_cycle, tensorRank_cycle] at hc
  · by_cases e₁ : T'.flatFirst.rank = 3
    · omega
    exact tensorRank_add_three_le_of_rank_flatFirst_eq_two T (by omega) (by omega)

/-- Let `T` be a tensor of rank at most three. Then the rank of `T ⊕ T'` is the rank of `T`
plus the rank of `T'`, for every tensor `T'` over every field. -/
theorem tensorRank_directSum_of_tensorRank_le_three_left {T : Tensor m n k F}
    (T' : Tensor m' n' k' F) (h : tensorRank T ≤ 3) :
    tensorRank (T.directSum T') = tensorRank T + tensorRank T' := by
  rw [← tensorRank_directSum_comm, tensorRank_directSum_of_tensorRank_le_three T' h, add_comm]

/-- Additivity holds over every field whenever one of the two summands has rank at most three.
If the smaller of the ranks of `T` and `T'` is at most three, then the rank of `T ⊕ T'` is the
rank of `T` plus the rank of `T'`. -/
theorem tensorRank_directSum_of_min_le_three (T : Tensor m n k F) (T' : Tensor m' n' k' F)
    (h : min (tensorRank T) (tensorRank T') ≤ 3) :
    tensorRank (T.directSum T') = tensorRank T + tensorRank T' := by
  rcases le_total (tensorRank T) (tensorRank T') with hle | hle
  · exact tensorRank_directSum_of_tensorRank_le_three_left T' (by omega)
  · exact tensorRank_directSum_of_tensorRank_le_three T (by omega)

end Field

end OpenTanuki
