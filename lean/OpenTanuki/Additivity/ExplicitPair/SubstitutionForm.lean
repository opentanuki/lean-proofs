import OpenTanuki.Additivity.ExplicitPair.Parameters
import OpenTanuki.Tensor.ThreeModeSubstitution

/-!
# The explicit pair: the substitution form

In each mode `i` the coordinates of the construction come in four blocks: the base, the slice
labels, the first auxiliary spaces and the right auxiliary spaces. Write `A_i` for the base
together with the auxiliary spaces of mode `i`, in this order, and `S_i` for the slice labels.
Moving the label block to the end of each mode turns the tensor of side `s` into a tensor with
base block in `A₀ ⊗ A₁ ⊗ A₂` and extra slices indexed by `S₀`, `S₁` and `S₂`, the form used by
substitution in all three modes. The base block is the scaled core padded into the spaces `A_i`,
and the extra slices of mode `i` are the attachment matrices `B_b` and `D_gc` of attachment `i`,
viewed in the two other spaces `A_j` and `A_k`.

This needs one property of the placement: each coordinate change `Φ` takes values in `A`, with
zero coordinates at the labels. The integral placement has this property.
-/

namespace OpenTanuki.Additivity.ExplicitPair

open Finset Matrix

variable {R : Type*} [CommRing R]

/-! ## Moving the labels to the end of a mode -/

section Blocks

variable {a b c d : ℕ}

/-- The relabeling that moves the label block of a mode to its end. A mode with blocks of sizes
`a`, `b`, `c`, `d` (base, labels, first auxiliary, right auxiliary) is indexed by
`Fin (a + b + c + d)`; the relabeled mode lists the base, first auxiliary and right auxiliary
blocks first and the labels last. -/
def blockPerm (a b c d : ℕ) : Fin (a + c + d + b) → Fin (a + b + c + d) :=
  Fin.addCases (motive := fun _ => Fin (a + b + c + d))
    (Fin.addCases (motive := fun _ => Fin (a + b + c + d))
      (Fin.addCases (motive := fun _ => Fin (a + b + c + d))
        (fun x => Fin.castAdd d (Fin.castAdd c (Fin.castAdd b x)))
        (fun u => Fin.castAdd d (Fin.natAdd (a + b) u)))
      (fun v => Fin.natAdd (a + b + c) v))
    (fun l => Fin.castAdd d (Fin.castAdd c (Fin.natAdd a l)))

/-- The relabeling sends a base coordinate to the same base coordinate. -/
@[simp] theorem blockPerm_base (x : Fin a) :
    blockPerm a b c d (Fin.castAdd b (Fin.castAdd d (Fin.castAdd c x))) =
      Fin.castAdd d (Fin.castAdd c (Fin.castAdd b x)) := by
  simp [blockPerm]

/-- The relabeling sends a first auxiliary coordinate to the same first auxiliary coordinate. -/
@[simp] theorem blockPerm_first (u : Fin c) :
    blockPerm a b c d (Fin.castAdd b (Fin.castAdd d (Fin.natAdd a u))) =
      Fin.castAdd d (Fin.natAdd (a + b) u) := by
  simp [blockPerm]

/-- The relabeling sends a right auxiliary coordinate to the same right auxiliary coordinate. -/
@[simp] theorem blockPerm_right (v : Fin d) :
    blockPerm a b c d (Fin.castAdd b (Fin.natAdd (a + c) v)) = Fin.natAdd (a + b + c) v := by
  simp [blockPerm]

/-- The relabeling sends a label coordinate, listed last, to the same label coordinate. -/
@[simp] theorem blockPerm_label (l : Fin b) :
    blockPerm a b c d (Fin.natAdd (a + c + d) l) =
      Fin.castAdd d (Fin.castAdd c (Fin.natAdd a l)) := by
  simp [blockPerm]

/-- Every coordinate of a mode is the image of a relabeled coordinate. -/
theorem blockPerm_surjective : Function.Surjective (blockPerm a b c d) := by
  intro y
  induction y using Fin.addCases with
  | left y =>
    induction y using Fin.addCases with
    | left y =>
      induction y using Fin.addCases with
      | left x => exact ⟨_, blockPerm_base x⟩
      | right l => exact ⟨_, blockPerm_label l⟩
    | right u => exact ⟨_, blockPerm_first u⟩
  | right v => exact ⟨_, blockPerm_right v⟩

/-- The relabeling is a bijection. -/
theorem blockPerm_bijective : Function.Bijective (blockPerm a b c d) := by
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨blockPerm_surjective, ?_⟩
  simp only [Fintype.card_fin]
  omega

/-- The part of a vector of a mode in its base and auxiliary blocks, in the relabeled order. -/
def restrictA : Vec (a + b + c + d) R →ₗ[R] Vec (a + c + d) R :=
  LinearMap.funLeft R R (blockPerm a b c d ∘ Fin.castAdd b)

/-- The part of a vector of a mode in its label block. -/
def restrictL : Vec (a + b + c + d) R →ₗ[R] Vec b R :=
  LinearMap.funLeft R R (blockPerm a b c d ∘ Fin.natAdd (a + c + d))

/-- Relabeling a vector of a mode gives its part in the base and auxiliary blocks followed by its
part in the label block. -/
theorem comp_blockPerm (y : Vec (a + b + c + d) R) :
    y ∘ blockPerm a b c d = Fin.append (restrictA y) (restrictL y) := by
  funext i
  induction i using Fin.addCases <;> simp [restrictA, restrictL, LinearMap.funLeft_apply]

/-- A vector of a mode is zero when its two parts are zero. -/
theorem eq_zero_of_restrict (y : Vec (a + b + c + d) R) (hA : restrictA y = 0)
    (hL : restrictL y = 0) : y = 0 := by
  have h := comp_blockPerm y
  rw [hA, hL] at h
  funext i
  obtain ⟨j, rfl⟩ := blockPerm_surjective (a := a) (b := b) (c := c) (d := d) i
  have := congrFun h j
  induction j using Fin.addCases <;> simp_all

/-- The concatenation of two zero vectors is zero. -/
theorem append_zero_zero {m n : ℕ} : Fin.append (0 : Vec m R) (0 : Vec n R) = 0 := by
  funext i
  induction i using Fin.addCases <;> simp

/-- The part outside the labels of a vector assembled from four blocks consists of its base, first
auxiliary and right auxiliary blocks. -/
theorem restrictA_blocks (x : Vec a R) (l : Vec b R) (u : Vec c R) (v : Vec d R) :
    restrictA (blocks x l u v) = Fin.append (Fin.append x u) v := by
  funext i
  induction i using Fin.addCases with
  | left i => induction i using Fin.addCases <;> simp [restrictA, blocks, LinearMap.funLeft_apply]
  | right i => simp [restrictA, blocks, LinearMap.funLeft_apply]

/-- The label part of a vector assembled from four blocks is its label block. -/
theorem restrictL_blocks (x : Vec a R) (l : Vec b R) (u : Vec c R) (v : Vec d R) :
    restrictL (blocks x l u v) = l := by
  funext i
  simp [restrictL, blocks, LinearMap.funLeft_apply]

/-- A base vector has no label part. -/
theorem restrictL_baseVec (x : Vec a R) : restrictL (baseVec x : Vec (a + b + c + d) R) = 0 :=
  restrictL_blocks x 0 0 0

/-- The label part of a label vector is the vector itself. -/
theorem restrictL_labelVec (l : Vec b R) : restrictL (labelVec l : Vec (a + b + c + d) R) = l :=
  restrictL_blocks 0 l 0 0

/-- A first auxiliary vector has no label part. -/
theorem restrictL_firstVec (u : Vec c R) : restrictL (firstVec u : Vec (a + b + c + d) R) = 0 :=
  restrictL_blocks 0 0 u 0

/-- A label vector has no part outside the labels. -/
theorem restrictA_labelVec (l : Vec b R) : restrictA (labelVec l : Vec (a + b + c + d) R) = 0 := by
  rw [labelVec, restrictA_blocks, append_zero_zero, append_zero_zero]

/-- The part outside the labels of a base vector is the vector in the base block. -/
theorem restrictA_baseVec (x : Vec a R) :
    restrictA (baseVec x : Vec (a + b + c + d) R) = Fin.append (Fin.append x 0) 0 :=
  restrictA_blocks x 0 0 0

/-- The part outside the labels of a first auxiliary vector is the vector in the first auxiliary
block. -/
theorem restrictA_firstVec (u : Vec c R) :
    restrictA (firstVec u : Vec (a + b + c + d) R) = Fin.append (Fin.append 0 u) 0 :=
  restrictA_blocks 0 0 u 0

/-- A vector placed in the last block has no label part. -/
theorem restrictL_append_zero_left (v : Vec d R) :
    restrictL (Fin.append (0 : Vec (a + b + c) R) v) = 0 := by
  funext i
  simp [restrictL, LinearMap.funLeft_apply]

end Blocks

/-! ## Algebra of tensors with extra slices -/

section WithSlices

variable {a₀ a₁ a₂ s₀ s₁ s₂ : ℕ}

/-- Assembling a tensor from a base block and extra slices is additive. -/
theorem withSlices_add (T T' : Tensor a₀ a₁ a₂ R) (M₀ M₀' : Tensor s₀ a₁ a₂ R)
    (M₁ M₁' : Tensor s₁ a₀ a₂ R) (M₂ M₂' : Tensor s₂ a₀ a₁ R) :
    Tensor.withSlices (T + T') (M₀ + M₀') (M₁ + M₁') (M₂ + M₂') =
      T.withSlices M₀ M₁ M₂ + T'.withSlices M₀' M₁' M₂' := by
  funext i j o
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    induction o using Fin.addCases <;> simp

/-- The tensor assembled from zero blocks is zero. -/
theorem withSlices_zero :
    Tensor.withSlices (0 : Tensor a₀ a₁ a₂ R) (0 : Tensor s₀ a₁ a₂ R) (0 : Tensor s₁ a₀ a₂ R)
      (0 : Tensor s₂ a₀ a₁ R) = 0 := by
  funext i j o
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    induction o using Fin.addCases <;> simp

/-- Assembling a tensor from a base block and extra slices commutes with scalar multiplication. -/
theorem withSlices_smul (x : R) (T : Tensor a₀ a₁ a₂ R) (M₀ : Tensor s₀ a₁ a₂ R)
    (M₁ : Tensor s₁ a₀ a₂ R) (M₂ : Tensor s₂ a₀ a₁ R) :
    x • T.withSlices M₀ M₁ M₂ = Tensor.withSlices (x • T) (x • M₀) (x • M₁) (x • M₂) := by
  funext i j o
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    induction o using Fin.addCases <;> simp

/-- Assembling a tensor from a base block and extra slices commutes with finite sums. -/
theorem withSlices_sum {ι : Type*} (A : Finset ι) (T : ι → Tensor a₀ a₁ a₂ R)
    (M₀ : ι → Tensor s₀ a₁ a₂ R) (M₁ : ι → Tensor s₁ a₀ a₂ R) (M₂ : ι → Tensor s₂ a₀ a₁ R) :
    Tensor.withSlices (∑ x ∈ A, T x) (∑ x ∈ A, M₀ x) (∑ x ∈ A, M₁ x) (∑ x ∈ A, M₂ x) =
      ∑ x ∈ A, (T x).withSlices (M₀ x) (M₁ x) (M₂ x) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [withSlices_zero]
  | insert x A hx ih => simp only [sum_insert hx, withSlices_add, ih]

/-- A pure tensor whose three factors lie in the base blocks. -/
theorem pure_append_base (x : Vec a₀ R) (y : Vec a₁ R) (z : Vec a₂ R) :
    Tensor.pure (Fin.append x (0 : Vec s₀ R)) (Fin.append y (0 : Vec s₁ R))
        (Fin.append z (0 : Vec s₂ R)) =
      Tensor.withSlices (Tensor.pure x y z) 0 0 0 := by
  funext i j o
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    induction o using Fin.addCases <;> simp [Tensor.pure]

/-- A pure tensor whose first factor lies in the slice block and whose other factors lie in the
base blocks is an extra slice of the first mode. -/
theorem pure_append_sliceFirst (l : Vec s₀ R) (y : Vec a₁ R) (z : Vec a₂ R) :
    Tensor.pure (Fin.append (0 : Vec a₀ R) l) (Fin.append y (0 : Vec s₁ R))
        (Fin.append z (0 : Vec s₂ R)) =
      Tensor.withSlices 0 (Tensor.pure l y z) 0 0 := by
  funext i j o
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    induction o using Fin.addCases <;> simp [Tensor.pure]

/-- A pure tensor whose second factor lies in the slice block and whose other factors lie in the
base blocks is an extra slice of the second mode. -/
theorem pure_append_sliceSecond (x : Vec a₀ R) (l : Vec s₁ R) (z : Vec a₂ R) :
    Tensor.pure (Fin.append x (0 : Vec s₀ R)) (Fin.append (0 : Vec a₁ R) l)
        (Fin.append z (0 : Vec s₂ R)) =
      Tensor.withSlices 0 0 (Tensor.pure l x z) 0 := by
  funext i j o
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    induction o using Fin.addCases <;> simp [Tensor.pure, mul_comm, mul_left_comm]

/-- A pure tensor whose third factor lies in the slice block and whose other factors lie in the
base blocks is an extra slice of the third mode. -/
theorem pure_append_sliceThird (x : Vec a₀ R) (y : Vec a₁ R) (l : Vec s₂ R) :
    Tensor.pure (Fin.append x (0 : Vec s₀ R)) (Fin.append y (0 : Vec s₁ R))
        (Fin.append (0 : Vec a₂ R) l) =
      Tensor.withSlices 0 0 0 (Tensor.pure l x y) := by
  funext i j o
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    induction o using Fin.addCases <;> simp [Tensor.pure, mul_comm, mul_left_comm]

/-- A sum of base tensors without extra slices is the base tensor of the sum. -/
theorem sum_withSlices_base {ι : Type*} (A : Finset ι) (T : ι → Tensor a₀ a₁ a₂ R) :
    ∑ x ∈ A, Tensor.withSlices (T x) (0 : Tensor s₀ a₁ a₂ R) (0 : Tensor s₁ a₀ a₂ R)
        (0 : Tensor s₂ a₀ a₁ R) = Tensor.withSlices (∑ x ∈ A, T x) 0 0 0 := by
  rw [← withSlices_sum]
  simp

/-- A sum of extra slices of the first mode is the extra slice of the sum. -/
theorem sum_withSlices_first {ι : Type*} (A : Finset ι) (M : ι → Tensor s₀ a₁ a₂ R) :
    ∑ x ∈ A, Tensor.withSlices (0 : Tensor a₀ a₁ a₂ R) (M x) (0 : Tensor s₁ a₀ a₂ R)
        (0 : Tensor s₂ a₀ a₁ R) = Tensor.withSlices 0 (∑ x ∈ A, M x) 0 0 := by
  rw [← withSlices_sum]
  simp

/-- A sum of extra slices of the second mode is the extra slice of the sum. -/
theorem sum_withSlices_second {ι : Type*} (A : Finset ι) (M : ι → Tensor s₁ a₀ a₂ R) :
    ∑ x ∈ A, Tensor.withSlices (0 : Tensor a₀ a₁ a₂ R) (0 : Tensor s₀ a₁ a₂ R) (M x)
        (0 : Tensor s₂ a₀ a₁ R) = Tensor.withSlices 0 0 (∑ x ∈ A, M x) 0 := by
  rw [← withSlices_sum]
  simp

/-- A sum of extra slices of the third mode is the extra slice of the sum. -/
theorem sum_withSlices_third {ι : Type*} (A : Finset ι) (M : ι → Tensor s₂ a₀ a₁ R) :
    ∑ x ∈ A, Tensor.withSlices (0 : Tensor a₀ a₁ a₂ R) (0 : Tensor s₀ a₁ a₂ R)
        (0 : Tensor s₁ a₀ a₂ R) (M x) = Tensor.withSlices 0 0 0 (∑ x ∈ A, M x) := by
  rw [← withSlices_sum]
  simp

/-- Extra slices of the first mode add. -/
theorem add_withSlices_first (M M' : Tensor s₀ a₁ a₂ R) :
    Tensor.withSlices (0 : Tensor a₀ a₁ a₂ R) M (0 : Tensor s₁ a₀ a₂ R) (0 : Tensor s₂ a₀ a₁ R) +
      Tensor.withSlices 0 M' 0 0 = Tensor.withSlices 0 (M + M') 0 0 := by
  rw [← withSlices_add]
  simp

/-- Extra slices of the second mode add. -/
theorem add_withSlices_second (M M' : Tensor s₁ a₀ a₂ R) :
    Tensor.withSlices (0 : Tensor a₀ a₁ a₂ R) (0 : Tensor s₀ a₁ a₂ R) M (0 : Tensor s₂ a₀ a₁ R) +
      Tensor.withSlices 0 0 M' 0 = Tensor.withSlices 0 0 (M + M') 0 := by
  rw [← withSlices_add]
  simp

/-- Extra slices of the third mode add. -/
theorem add_withSlices_third (M M' : Tensor s₂ a₀ a₁ R) :
    Tensor.withSlices (0 : Tensor a₀ a₁ a₂ R) (0 : Tensor s₀ a₁ a₂ R) (0 : Tensor s₁ a₀ a₂ R) M +
      Tensor.withSlices 0 0 0 M' = Tensor.withSlices 0 0 0 (M + M') := by
  rw [← withSlices_add]
  simp

end WithSlices

/-! ## Reindexing -/

section Reindex

variable {m n k m' n' k' : ℕ}

/-- Reindexing is additive. -/
theorem reindex_add (T T' : Tensor m n k R) (f : Fin m' → Fin m) (g : Fin n' → Fin n)
    (h : Fin k' → Fin k) : (T + T').reindex f g h = T.reindex f g h + T'.reindex f g h := rfl

/-- Reindexing commutes with scalar multiplication. -/
theorem reindex_smul (x : R) (T : Tensor m n k R) (f : Fin m' → Fin m) (g : Fin n' → Fin n)
    (h : Fin k' → Fin k) : (x • T).reindex f g h = x • T.reindex f g h := rfl

/-- Reindexing commutes with finite sums. -/
theorem reindex_sum {ι : Type*} (A : Finset ι) (T : ι → Tensor m n k R) (f : Fin m' → Fin m)
    (g : Fin n' → Fin n) (h : Fin k' → Fin k) :
    (∑ x ∈ A, T x).reindex f g h = ∑ x ∈ A, (T x).reindex f g h := by
  funext i j o
  simp [Tensor.reindex, Finset.sum_apply]

/-- Reindexing a pure tensor reindexes its three factors. -/
theorem reindex_pure (x : Vec m R) (y : Vec n R) (z : Vec k R) (f : Fin m' → Fin m)
    (g : Fin n' → Fin n) (h : Fin k' → Fin k) :
    (Tensor.pure x y z).reindex f g h = Tensor.pure (x ∘ f) (y ∘ g) (z ∘ h) := rfl

/-- Reindexing by bijections in the three modes preserves the rank. -/
theorem tensorRank_reindex_of_bijective (T : Tensor m n k R) {f : Fin m' → Fin m}
    {g : Fin n' → Fin n} {h : Fin k' → Fin k} (hf : Function.Bijective f)
    (hg : Function.Bijective g) (hh : Function.Bijective h) :
    tensorRank (T.reindex f g h) = tensorRank T := by
  refine le_antisymm (tensorRank_reindex_le T f g h) ?_
  have e : (T.reindex f g h).reindex (Equiv.ofBijective f hf).symm (Equiv.ofBijective g hg).symm
      (Equiv.ofBijective h hh).symm = T := by
    funext i j o
    simp only [Tensor.reindex]
    rw [show f ((Equiv.ofBijective f hf).symm i) = i from Equiv.ofBijective_apply_symm_apply f hf i,
      show g ((Equiv.ofBijective g hg).symm j) = j from Equiv.ofBijective_apply_symm_apply g hg j,
      show h ((Equiv.ofBijective h hh).symm o) = o from Equiv.ofBijective_apply_symm_apply h hh o]
  calc tensorRank T = tensorRank ((T.reindex f g h).reindex (Equiv.ofBijective f hf).symm
        (Equiv.ofBijective g hg).symm (Equiv.ofBijective h hh).symm) := by rw [e]
    _ ≤ tensorRank (T.reindex f g h) := tensorRank_reindex_le _ _ _ _

/-- The block map `f ⊕ f'` on the coordinates of a direct sum: `f` on the first block and `f'` on
the second. -/
def sumMap {p p' q q' : ℕ} (f : Fin p' → Fin p) (f' : Fin q' → Fin q) :
    Fin (p' + q') → Fin (p + q) :=
  Fin.addCases (motive := fun _ => Fin (p + q)) (fun i => Fin.castAdd q (f i))
    (fun i => Fin.natAdd p (f' i))

/-- Reindexing a direct sum by block maps reindexes each summand. -/
theorem directSum_reindex {m₂ n₂ k₂ m₂' n₂' k₂' : ℕ} (T : Tensor m n k R)
    (T' : Tensor m₂ n₂ k₂ R) (f : Fin m' → Fin m) (g : Fin n' → Fin n) (h : Fin k' → Fin k)
    (f' : Fin m₂' → Fin m₂) (g' : Fin n₂' → Fin n₂) (h' : Fin k₂' → Fin k₂) :
    (T.directSum T').reindex (sumMap f f') (sumMap g g') (sumMap h h') =
      (T.reindex f g h).directSum (T'.reindex f' g' h') := by
  funext i j o
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    induction o using Fin.addCases <;> simp [sumMap, Tensor.reindex, Tensor.directSum]

end Reindex

/-! ## Reindexing the three attachments -/

section Attachments

variable {a₀ a₁ a₂ s₀ s₁ s₂ D₀ D₁ D₂ t p u : ℕ}
  (σ₀ : Fin (a₀ + s₀) → Fin D₀) (σ₁ : Fin (a₁ + s₁) → Fin D₁) (σ₂ : Fin (a₂ + s₂) → Fin D₂)

/-- The terms of an attachment with slice mode 0, first matrix mode 2 and right matrix mode 1,
reindexed so that each factor lies in one block, form extra slices of the first mode. -/
theorem reindex_localTerms_first (labB : Fin t → Vec D₀ R) (labD : Fin p → Fin u → Vec D₀ R)
    (fB : Fin t → Vec D₂ R) (fD : Fin p → Fin u → Vec D₂ R) (rB : Fin t → Vec D₁ R)
    (rD : Fin u → Vec D₁ R) (labB' : Fin t → Vec s₀ R) (labD' : Fin p → Fin u → Vec s₀ R)
    (fB' : Fin t → Vec a₂ R) (fD' : Fin p → Fin u → Vec a₂ R) (rB' : Fin t → Vec a₁ R)
    (rD' : Fin u → Vec a₁ R)
    (hlB : ∀ b, labB b ∘ σ₀ = Fin.append 0 (labB' b))
    (hlD : ∀ g c, labD g c ∘ σ₀ = Fin.append 0 (labD' g c))
    (hfB : ∀ b, fB b ∘ σ₂ = Fin.append (fB' b) 0) (hfD : ∀ g c, fD g c ∘ σ₂ = Fin.append (fD' g c) 0)
    (hrB : ∀ b, rB b ∘ σ₁ = Fin.append (rB' b) 0) (hrD : ∀ c, rD c ∘ σ₁ = Fin.append (rD' c) 0) :
    ((localTerms labB labD fB fD rB rD).swap.cycle).reindex σ₀ σ₁ σ₂ =
      Tensor.withSlices 0 ((localTerms labB' labD' fB' fD' rB' rD').swap.cycle) 0 0 := by
  simp only [localTerms, Tensor.swap_add, Tensor.cycle_add, Tensor.swap_sum, Tensor.cycle_sum,
    Tensor.swap_pure, Tensor.cycle_pure, reindex_add, reindex_sum, reindex_pure, hlB, hlD, hfB,
    hfD, hrB, hrD, pure_append_sliceFirst, sum_withSlices_first, add_withSlices_first]

/-- The terms of an attachment with slice mode 1, first matrix mode 2 and right matrix mode 0,
reindexed so that each factor lies in one block, form extra slices of the second mode. -/
theorem reindex_localTerms_second (labB : Fin t → Vec D₁ R) (labD : Fin p → Fin u → Vec D₁ R)
    (fB : Fin t → Vec D₂ R) (fD : Fin p → Fin u → Vec D₂ R) (rB : Fin t → Vec D₀ R)
    (rD : Fin u → Vec D₀ R) (labB' : Fin t → Vec s₁ R) (labD' : Fin p → Fin u → Vec s₁ R)
    (fB' : Fin t → Vec a₂ R) (fD' : Fin p → Fin u → Vec a₂ R) (rB' : Fin t → Vec a₀ R)
    (rD' : Fin u → Vec a₀ R)
    (hlB : ∀ b, labB b ∘ σ₁ = Fin.append 0 (labB' b))
    (hlD : ∀ g c, labD g c ∘ σ₁ = Fin.append 0 (labD' g c))
    (hfB : ∀ b, fB b ∘ σ₂ = Fin.append (fB' b) 0) (hfD : ∀ g c, fD g c ∘ σ₂ = Fin.append (fD' g c) 0)
    (hrB : ∀ b, rB b ∘ σ₀ = Fin.append (rB' b) 0) (hrD : ∀ c, rD c ∘ σ₀ = Fin.append (rD' c) 0) :
    ((localTerms labB labD fB fD rB rD).cycle.cycle).reindex σ₀ σ₁ σ₂ =
      Tensor.withSlices 0 0 ((localTerms labB' labD' fB' fD' rB' rD').swap.cycle) 0 := by
  simp only [localTerms, Tensor.swap_add, Tensor.cycle_add, Tensor.swap_sum, Tensor.cycle_sum,
    Tensor.swap_pure, Tensor.cycle_pure, reindex_add, reindex_sum, reindex_pure, hlB, hlD, hfB,
    hfD, hrB, hrD, pure_append_sliceSecond, sum_withSlices_second, add_withSlices_second]

/-- The terms of an attachment with slice mode 2, first matrix mode 0 and right matrix mode 1,
reindexed so that each factor lies in one block, form extra slices of the third mode. -/
theorem reindex_localTerms_third (labB : Fin t → Vec D₂ R) (labD : Fin p → Fin u → Vec D₂ R)
    (fB : Fin t → Vec D₀ R) (fD : Fin p → Fin u → Vec D₀ R) (rB : Fin t → Vec D₁ R)
    (rD : Fin u → Vec D₁ R) (labB' : Fin t → Vec s₂ R) (labD' : Fin p → Fin u → Vec s₂ R)
    (fB' : Fin t → Vec a₀ R) (fD' : Fin p → Fin u → Vec a₀ R) (rB' : Fin t → Vec a₁ R)
    (rD' : Fin u → Vec a₁ R)
    (hlB : ∀ b, labB b ∘ σ₂ = Fin.append 0 (labB' b))
    (hlD : ∀ g c, labD g c ∘ σ₂ = Fin.append 0 (labD' g c))
    (hfB : ∀ b, fB b ∘ σ₀ = Fin.append (fB' b) 0) (hfD : ∀ g c, fD g c ∘ σ₀ = Fin.append (fD' g c) 0)
    (hrB : ∀ b, rB b ∘ σ₁ = Fin.append (rB' b) 0) (hrD : ∀ c, rD c ∘ σ₁ = Fin.append (rD' c) 0) :
    ((localTerms labB labD fB fD rB rD).cycle).reindex σ₀ σ₁ σ₂ =
      Tensor.withSlices 0 0 0 (localTerms labB' labD' fB' fD' rB' rD') := by
  simp only [localTerms, Tensor.cycle_add, Tensor.cycle_sum, Tensor.cycle_pure, reindex_add,
    reindex_sum, reindex_pure, hlB, hlD, hfB, hfD, hrB, hrD, pure_append_sliceThird,
    sum_withSlices_third, add_withSlices_third]

/-- A sum of pure tensors whose factors lie in the base blocks, reindexed, is a base tensor. -/
theorem reindex_sum_pure_base {ι : Type*} (A : Finset ι) (x : ι → Vec D₀ R) (y : ι → Vec D₁ R)
    (z : ι → Vec D₂ R) (x' : ι → Vec a₀ R) (y' : ι → Vec a₁ R) (z' : ι → Vec a₂ R)
    (hx : ∀ h, x h ∘ σ₀ = Fin.append (x' h) 0) (hy : ∀ h, y h ∘ σ₁ = Fin.append (y' h) 0)
    (hz : ∀ h, z h ∘ σ₂ = Fin.append (z' h) 0) :
    (∑ h ∈ A, Tensor.pure (x h) (y h) (z h)).reindex σ₀ σ₁ σ₂ =
      Tensor.withSlices (∑ h ∈ A, Tensor.pure (x' h) (y' h) (z' h))
        (0 : Tensor s₀ a₁ a₂ R) (0 : Tensor s₁ a₀ a₂ R) (0 : Tensor s₂ a₀ a₁ R) := by
  simp only [reindex_sum, reindex_pure, hx, hy, hz, pure_append_base, sum_withSlices_base]

end Attachments

/-! ## The substitution form of the construction -/

namespace Shape

variable (S : Shape)

/-- The dimension of `A₀`: the base of mode 0, the first auxiliary space of attachment 2 and the
right auxiliary space of attachment 1. -/
abbrev a₀ : ℕ := S.n 0 + S.t 2 + S.r 1

/-- The dimension of `A₁`: the base of mode 1 and the right auxiliary spaces of attachments 0
and 2. -/
abbrev a₁ : ℕ := S.n 1 + 0 + (S.r 0 + S.r 2)

/-- The dimension of `A₂`: the base of mode 2 and the first auxiliary spaces of attachments 0
and 1. -/
abbrev a₂ : ℕ := S.n 2 + (S.t 0 + S.t 1) + 0

/-- The relabeling of mode 0 that moves the labels of attachment 0 to the end. -/
def σ₀ : Fin (S.a₀ + S.labels₀) → Fin S.dim₀ := blockPerm (S.n 0) S.labels₀ (S.t 2) (S.r 1)

/-- The relabeling of mode 1 that moves the labels of attachment 1 to the end. -/
def σ₁ : Fin (S.a₁ + S.labels₁) → Fin S.dim₁ := blockPerm (S.n 1) S.labels₁ 0 (S.r 0 + S.r 2)

/-- The relabeling of mode 2 that moves the labels of attachment 2 to the end. -/
def σ₂ : Fin (S.a₂ + S.labels₂) → Fin S.dim₂ :=
  blockPerm (S.n 2) S.labels₂ (S.t 0 + S.t 1) 0

/-- The part in `A₀` of a vector of mode 0. -/
def toA₀ : Vec S.dim₀ R →ₗ[R] Vec S.a₀ R := restrictA (b := S.labels₀)

/-- The part in `A₁` of a vector of mode 1. -/
def toA₁ : Vec S.dim₁ R →ₗ[R] Vec S.a₁ R := restrictA (b := S.labels₁)

/-- The part in `A₂` of a vector of mode 2. -/
def toA₂ : Vec S.dim₂ R →ₗ[R] Vec S.a₂ R := restrictA (b := S.labels₂)

/-- The label part of a vector of mode 0. -/
def toS₀ : Vec S.dim₀ R →ₗ[R] Vec S.labels₀ R := restrictL (a := S.n 0) (c := S.t 2) (d := S.r 1)

/-- The label part of a vector of mode 1. -/
def toS₁ : Vec S.dim₁ R →ₗ[R] Vec S.labels₁ R :=
  restrictL (a := S.n 1) (c := 0) (d := S.r 0 + S.r 2)

/-- The label part of a vector of mode 2. -/
def toS₂ : Vec S.dim₂ R →ₗ[R] Vec S.labels₂ R :=
  restrictL (a := S.n 2) (c := S.t 0 + S.t 1) (d := 0)

/-- Relabeling a vector of mode 0 gives its part in `A₀` followed by its label part. -/
theorem comp_σ₀ (y : Vec S.dim₀ R) : y ∘ S.σ₀ = Fin.append (S.toA₀ y) (S.toS₀ y) :=
  comp_blockPerm y

/-- Relabeling a vector of mode 1 gives its part in `A₁` followed by its label part. -/
theorem comp_σ₁ (y : Vec S.dim₁ R) : y ∘ S.σ₁ = Fin.append (S.toA₁ y) (S.toS₁ y) :=
  comp_blockPerm y

/-- Relabeling a vector of mode 2 gives its part in `A₂` followed by its label part. -/
theorem comp_σ₂ (y : Vec S.dim₂ R) : y ∘ S.σ₂ = Fin.append (S.toA₂ y) (S.toS₂ y) :=
  comp_blockPerm y

/-- The relabeling of mode 0 is a bijection. -/
theorem σ₀_bijective : Function.Bijective S.σ₀ := blockPerm_bijective

/-- The relabeling of mode 1 is a bijection. -/
theorem σ₁_bijective : Function.Bijective S.σ₁ := blockPerm_bijective

/-- The relabeling of mode 2 is a bijection. -/
theorem σ₂_bijective : Function.Bijective S.σ₂ := blockPerm_bijective

end Shape

namespace Placement

variable {S : Shape} (L : Placement S R)

/-- The placement avoids the labels: each coordinate change `Φ` takes values in the base and
auxiliary blocks of its right mode, with zero coordinates at the slice labels. -/
def AvoidsLabels : Prop :=
  (∀ v, S.toS₁ (L.Φ₀ *ᵥ v) = 0) ∧ (∀ v, S.toS₀ (L.Φ₁ *ᵥ v) = 0) ∧ (∀ v, S.toS₁ (L.Φ₂ *ᵥ v) = 0)

end Placement

/-- The integral coordinate change has no label part when its two placing maps have none. -/
theorem restrictL_adjChange {n r a b c d : ℕ} (base : Vec n R →ₗ[R] Vec (a + b + c + d) R)
    (slot : Vec r R →ₗ[R] Vec (a + b + c + d) R) (hb : ∀ x, restrictL (base x) = 0)
    (hs : ∀ w, restrictL (slot w) = 0) (v : Vec (n + r) R) :
    restrictL (adjChange base slot v) = 0 := by
  simp only [adjChange, LinearMap.add_apply, LinearMap.comp_apply, map_add, hb, hs, add_zero]

private theorem restrictL_appendRight {a b c d : ℕ} (w : Vec d R) :
    restrictL (appendRight w : Vec (a + b + c + d) R) = 0 :=
  restrictL_append_zero_left w

private theorem restrictL_base3 {n b c d : ℕ} (x : Vec n R) :
    restrictL (appendLeft (appendLeft (appendLeft x)) : Vec (n + b + c + d) R) = 0 :=
  restrictL_baseVec x

/-- The integral placement avoids the labels. -/
theorem Shape.adjPlacement_avoidsLabels (S : Shape) (R : Type*) [CommRing R] :
    (S.adjPlacement R).AvoidsLabels := by
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_⟩
  · dsimp only [Shape.adjPlacement]
    rw [LinearMap.toMatrix'_mulVec, LinearMap.smul_apply, map_smul, Shape.toS₁,
      restrictL_adjChange _ _ (fun x => ?_) (fun w => ?_), smul_zero]
    · exact restrictL_base3 x
    · simp only [LinearMap.comp_apply]
      exact restrictL_appendRight _
  · dsimp only [Shape.adjPlacement]
    rw [LinearMap.toMatrix'_mulVec, LinearMap.smul_apply, map_smul, Shape.toS₀,
      restrictL_adjChange _ _ (fun x => ?_) (fun w => ?_), smul_zero]
    · exact restrictL_base3 x
    · exact restrictL_appendRight _
  · dsimp only [Shape.adjPlacement]
    rw [LinearMap.toMatrix'_mulVec, LinearMap.smul_apply, map_smul, Shape.toS₁,
      restrictL_adjChange _ _ (fun x => ?_) (fun w => ?_), smul_zero]
    · exact restrictL_base3 x
    · simp only [LinearMap.comp_apply]
      exact restrictL_appendRight _

namespace Params

variable {S : Shape} (P : Params S R) (L : Placement S R)

/-- The core of side `s` padded into the spaces `A₀`, `A₁`, `A₂`, without the scale. -/
def baseCore (s : Fin 2) : Tensor S.a₀ S.a₁ S.a₂ R :=
  ∑ h, Tensor.pure (S.toA₀ (S.base₀ (P.x s 0 h))) (S.toA₁ (S.base₁ (P.x s 1 h)))
    (S.toA₂ (S.base₂ (P.x s 2 h)))

/-- The attachment matrices of attachment 0 on side `s`, as the extra slices of mode 0: the slice
labelled `b` is `B_b` and the slice labelled `(g, c)` is `D_gc`, each a matrix with rows in `A₁`
and columns in `A₂`. -/
def attach₀ (s : Fin 2) : Tensor S.labels₀ S.a₁ S.a₂ R :=
  (localTerms (fun b => (labelB b : Vec S.labels₀ R)) (fun g c => labelD g c)
    (fun b => S.toA₂ (S.F₀ b))
    (fun g c => S.toA₂ (leftD S.base₂ (P.W₀ s) (localQ S.u₀ (S.n 1)) (P.V 0) P.M₀ S.F₀ g c))
    (fun b => S.toA₁ (L.Φ₀ *ᵥ -P.M₀ b)) (fun c => S.toA₁ (L.Φ₀ *ᵥ Pi.single c 1))).swap.cycle

/-- The attachment matrices of attachment 1 on side `s`, as the extra slices of mode 1: matrices
with rows in `A₀` and columns in `A₂`. -/
def attach₁ (s : Fin 2) : Tensor S.labels₁ S.a₀ S.a₂ R :=
  (localTerms (fun b => (labelB b : Vec S.labels₁ R)) (fun g c => labelD g c)
    (fun b => S.toA₂ (S.F₁ b))
    (fun g c => S.toA₂ (leftD S.base₂ (P.W₁ s) (localQ S.u₁ (S.n 0)) (P.V 1) P.M₁ S.F₁ g c))
    (fun b => S.toA₀ (L.Φ₁ *ᵥ -P.M₁ b)) (fun c => S.toA₀ (L.Φ₁ *ᵥ Pi.single c 1))).swap.cycle

/-- The attachment matrices of attachment 2 on side `s`, as the extra slices of mode 2: matrices
with rows in `A₀` and columns in `A₁`. -/
def attach₂ (s : Fin 2) : Tensor S.labels₂ S.a₀ S.a₁ R :=
  localTerms (fun b => (labelB b : Vec S.labels₂ R)) (fun g c => labelD g c)
    (fun b => S.toA₀ (S.F₂ b))
    (fun g c => S.toA₀ (leftD S.base₀ (P.W₂ s) (localQ S.u₂ (S.n 1)) (P.V 2) P.M₂ S.F₂ g c))
    (fun b => S.toA₁ (L.Φ₂ *ᵥ -P.M₂ b)) (fun c => S.toA₁ (L.Φ₂ *ᵥ Pi.single c 1))

private theorem restrictL_leftD {a b c d p t u n nj : ℕ}
    (baseJ : Vec nj R → Vec (a + b + c + d) R) (hb : ∀ x, restrictL (baseJ x) = 0)
    (W : Fin p → Matrix (Fin nj) (Fin n) R) (Q : Matrix (Fin u) (Fin n) R)
    (V : Matrix (Fin t) (Fin p) R) (M : Matrix (Fin t) (Fin u) R) (F : Fin t → Vec (a + b + c + d) R)
    (hF : ∀ b, restrictL (F b) = 0) (g : Fin p) (c' : Fin u) :
    restrictL (leftD baseJ W Q V M F g c') = 0 := by
  simp only [leftD, map_add, map_sum, map_smul, hb, hF, smul_zero, Finset.sum_const_zero, add_zero]

/-- The substitution form. Let the placement avoid the labels. Relabel each mode so that its slice
labels come last. Then the tensor of side `s` becomes the tensor with base block `λ C^s`, the
scaled core padded into `A₀ ⊗ A₁ ⊗ A₂`, whose extra slices in mode `i` are the attachment
matrices of attachment `i`. -/
theorem tensor_reindex (hL : L.AvoidsLabels) (s : Fin 2) :
    (P.tensor L s).reindex S.σ₀ S.σ₁ S.σ₂ =
      (L.scale • P.baseCore s).withSlices (P.attach₀ L s) (P.attach₁ L s) (P.attach₂ L s) := by
  have hcore : (L.scale • P.core s).reindex S.σ₀ S.σ₁ S.σ₂ =
      Tensor.withSlices (L.scale • P.baseCore s) 0 0 0 := by
    rw [reindex_smul, core, reindex_sum_pure_base S.σ₀ S.σ₁ S.σ₂ _ _ _ _
      (fun h => S.toA₀ (S.base₀ (P.x s 0 h))) (fun h => S.toA₁ (S.base₁ (P.x s 1 h)))
      (fun h => S.toA₂ (S.base₂ (P.x s 2 h)))]
    · rw [withSlices_smul, smul_zero, smul_zero, smul_zero, baseCore]
    · intro h
      rw [Shape.comp_σ₀, Shape.toS₀, Shape.base₀, restrictL_baseVec]
    · intro h
      rw [Shape.comp_σ₁, Shape.toS₁, Shape.base₁, restrictL_baseVec]
    · intro h
      rw [Shape.comp_σ₂, Shape.toS₂, Shape.base₂, restrictL_baseVec]
  have h₀ : (P.slices₀ L s).reindex S.σ₀ S.σ₁ S.σ₂ = Tensor.withSlices 0 (P.attach₀ L s) 0 0 := by
    refine reindex_localTerms_first S.σ₀ S.σ₁ S.σ₂ _ _ _ _ _ _ _ _ _ _ _ _ (fun b => ?_)
      (fun g c => ?_) (fun b => ?_) (fun g c => ?_) (fun b => ?_) (fun c => ?_)
    · rw [Shape.comp_σ₀, Shape.toA₀, Shape.toS₀, restrictA_labelVec, restrictL_labelVec]
    · rw [Shape.comp_σ₀, Shape.toA₀, Shape.toS₀, restrictA_labelVec, restrictL_labelVec]
    · rw [Shape.comp_σ₂, Shape.toS₂, Shape.F₀, restrictL_firstVec]
    · rw [Shape.comp_σ₂, Shape.toS₂, restrictL_leftD S.base₂ (fun x => restrictL_baseVec x)
        _ _ _ _ S.F₀ (fun b => restrictL_firstVec _)]
    · rw [Shape.comp_σ₁, hL.1]
    · rw [Shape.comp_σ₁, hL.1]
  have h₁ : (P.slices₁ L s).reindex S.σ₀ S.σ₁ S.σ₂ = Tensor.withSlices 0 0 (P.attach₁ L s) 0 := by
    refine reindex_localTerms_second S.σ₀ S.σ₁ S.σ₂ _ _ _ _ _ _ _ _ _ _ _ _ (fun b => ?_)
      (fun g c => ?_) (fun b => ?_) (fun g c => ?_) (fun b => ?_) (fun c => ?_)
    · rw [Shape.comp_σ₁, Shape.toA₁, Shape.toS₁, restrictA_labelVec, restrictL_labelVec]
    · rw [Shape.comp_σ₁, Shape.toA₁, Shape.toS₁, restrictA_labelVec, restrictL_labelVec]
    · rw [Shape.comp_σ₂, Shape.toS₂, Shape.F₁, restrictL_firstVec]
    · rw [Shape.comp_σ₂, Shape.toS₂, restrictL_leftD S.base₂ (fun x => restrictL_baseVec x)
        _ _ _ _ S.F₁ (fun b => restrictL_firstVec _)]
    · rw [Shape.comp_σ₀, hL.2.1]
    · rw [Shape.comp_σ₀, hL.2.1]
  have h₂ : (P.slices₂ L s).reindex S.σ₀ S.σ₁ S.σ₂ = Tensor.withSlices 0 0 0 (P.attach₂ L s) := by
    refine reindex_localTerms_third S.σ₀ S.σ₁ S.σ₂ _ _ _ _ _ _ _ _ _ _ _ _ (fun b => ?_)
      (fun g c => ?_) (fun b => ?_) (fun g c => ?_) (fun b => ?_) (fun c => ?_)
    · rw [Shape.comp_σ₂, Shape.toA₂, Shape.toS₂, restrictA_labelVec, restrictL_labelVec]
    · rw [Shape.comp_σ₂, Shape.toA₂, Shape.toS₂, restrictA_labelVec, restrictL_labelVec]
    · rw [Shape.comp_σ₀, Shape.toS₀, Shape.F₂, restrictL_firstVec]
    · rw [Shape.comp_σ₀, Shape.toS₀, restrictL_leftD S.base₀ (fun x => restrictL_baseVec x)
        _ _ _ _ S.F₂ (fun b => restrictL_firstVec _)]
    · rw [Shape.comp_σ₁, hL.2.2]
    · rw [Shape.comp_σ₁, hL.2.2]
  rw [tensor, reindex_add, reindex_add, reindex_add, hcore, h₀, h₁, h₂, ← withSlices_add,
    ← withSlices_add, ← withSlices_add]
  simp

/-- The tensor of side `s` and its substitution form have the same rank, since the relabelings
are bijections. -/
theorem tensorRank_tensor_eq_withSlices (hL : L.AvoidsLabels) (s : Fin 2) :
    tensorRank (P.tensor L s) =
      tensorRank ((L.scale • P.baseCore s).withSlices (P.attach₀ L s) (P.attach₁ L s)
        (P.attach₂ L s)) := by
  rw [← P.tensor_reindex L hL s,
    tensorRank_reindex_of_bijective _ S.σ₀_bijective S.σ₁_bijective S.σ₂_bijective]

/-- The substitution form of the direct sum: relabeling each mode of the direct sum of the two
tensors by the relabelings of the summands gives the direct sum of their substitution forms. -/
theorem directSum_reindex_eq_withSlices (hL : L.AvoidsLabels) :
    ((P.tensor L 0).directSum (P.tensor L 1)).reindex (sumMap S.σ₀ S.σ₀) (sumMap S.σ₁ S.σ₁)
        (sumMap S.σ₂ S.σ₂) =
      ((L.scale • P.baseCore 0).withSlices (P.attach₀ L 0) (P.attach₁ L 0) (P.attach₂ L 0)).directSum
        ((L.scale • P.baseCore 1).withSlices (P.attach₀ L 1) (P.attach₁ L 1) (P.attach₂ L 1)) := by
  rw [directSum_reindex, P.tensor_reindex L hL, P.tensor_reindex L hL]

end Params

/-- The tensors of the explicit pair, before the scaling by `12!² · D_*`, in substitution form.
Over every commutative ring `K`, relabeling each mode so that the slice labels come last turns
the tensor of side `s` built from the cast parameters into the tensor with base block the scaled
core padded into `A₀ ⊗ A₁ ⊗ A₂`, whose extra slices in mode `i` are the attachment matrices of
attachment `i`. -/
theorem explicitShape_tensor_reindex (K : Type*) [CommRing K] (P : Params explicitShape K)
    (s : Fin 2) :
    (P.tensor (explicitPlacement K) s).reindex explicitShape.σ₀ explicitShape.σ₁ explicitShape.σ₂ =
      ((explicitPlacement K).scale • P.baseCore s).withSlices (P.attach₀ (explicitPlacement K) s)
        (P.attach₁ (explicitPlacement K) s) (P.attach₂ (explicitPlacement K) s) :=
  P.tensor_reindex _ (explicitShape.adjPlacement_avoidsLabels K) s

/-- The integer tensors of the explicit pair in substitution form. Relabeling each mode of `T_s`
so that the slice labels come last gives the tensor whose base block is `c λ C^s`, the core
scaled by `c λ` and padded into `A₀ ⊗ A₁ ⊗ A₂`, and whose extra slices in mode `i` are the
attachment matrices of attachment `i` multiplied by `c`. Here `c = 12!² · D_*` and
`λ = (∏_{j ≤ 11} j!)²` is the scale of the integral placement. -/
theorem explicitTensor_reindex (s : Fin 2) :
    (explicitTensor s).reindex explicitShape.σ₀ explicitShape.σ₁ explicitShape.σ₂ =
      Tensor.withSlices
        ((((Nat.factorial 12 ^ 2 * Explicit.normalizer : ℕ) : ℤ) * (explicitPlacement ℤ).scale) •
          explicitParams.baseCore s)
        (((Nat.factorial 12 ^ 2 * Explicit.normalizer : ℕ) : ℤ) •
          explicitParams.attach₀ (explicitPlacement ℤ) s)
        (((Nat.factorial 12 ^ 2 * Explicit.normalizer : ℕ) : ℤ) •
          explicitParams.attach₁ (explicitPlacement ℤ) s)
        (((Nat.factorial 12 ^ 2 * Explicit.normalizer : ℕ) : ℤ) •
          explicitParams.attach₂ (explicitPlacement ℤ) s) := by
  change (((Nat.factorial 12 ^ 2 * Explicit.normalizer : ℕ) : ℤ) •
    explicitParams.tensor (explicitPlacement ℤ) s).reindex explicitShape.σ₀ explicitShape.σ₁
      explicitShape.σ₂ = _
  rw [reindex_smul, explicitShape_tensor_reindex, withSlices_smul, smul_smul]

end OpenTanuki.Additivity.ExplicitPair
