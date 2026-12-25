import OpenTanuki.Tensor.Additivity
import OpenTanuki.Tensor.Slices

/-! Substitution in all three modes, after Shitov (2019), Lemmas 2 and 3. The coordinates
`Fin (a + s)` of a mode split into a base block, the coordinates `Fin.castAdd s i` for `i < a`,
followed by a slice block, the coordinates `Fin.natAdd a b` for `b < s`. Let `T` be a base tensor
of format `a₀ × a₁ × a₂`. The extra slices of the first mode form a tensor `M₀` of format
`s₀ × a₁ × a₂`, whose first-mode slice `M₀ b` is a matrix of format `a₁ × a₂`. Likewise, the extra
slices of the second mode form a tensor `M₁` of format `s₁ × a₀ × a₂`, and those of the third mode
a tensor `M₂` of format `s₂ × a₀ × a₁`. The tensor `T.withSlices M₀ M₁ M₂` has format
`(a₀ + s₀) × (a₁ + s₁) × (a₂ + s₂)`. Its base block is `T`, and its first-mode slice at the `b`-th
coordinate of the slice block is `M₀ b`, placed in the base blocks of the other two modes; the
other two modes are alike. Every entry with two coordinates in slice blocks is zero, so each extra
slice is supported in the base blocks of the other two modes.

For vectors `z₀ b` of length `a₀`, `z₁ b` of length `a₁`, and `z₂ c` of length `a₂`, the tensor
`T.addSliceTerms M₀ M₁ M₂ z₀ z₁ z₂` of format `a₀ × a₁ × a₂` is
`T + ∑ b, z₀ b ⊗₀ M₀ b + ∑ b, z₁ b ⊗₁ M₁ b + ∑ c, z₂ c ⊗₂ M₂ c`, where `z ⊗ᵢ M` puts the vector
`z` in mode `i` and the matrix `M` in the other two modes in their order. If the extra slices of
each mode are linearly independent, then some choice of the vectors satisfies

`s₀ + s₁ + s₂ + tensorRank (T.addSliceTerms M₀ M₁ M₂ z₀ z₁ z₂) ≤
tensorRank (T.withSlices M₀ M₁ M₂)`.

The proof substitutes one mode at a time. In the first mode, the slice-block parts of the first
factors of a minimal decomposition span the whole slice block, because the extra slices are
linearly independent, so `s₀` of these parts are linearly independent. The linear map onto the
base block that fixes the base block and kills the `s₀` chosen factors removes their terms. It
sends the `b`-th extra slice to `z₀ b ⊗₀ M₀ b` for some vector `z₀ b`, and it leaves the extra
slices of the other modes unchanged, since these are supported in the base block of the first
mode. The second and third modes follow by cycling.

For the direct sum of two such tensors, relabeling the coordinates of each mode gathers the two
base blocks and the two slice blocks. The result is the tensor with base `T ⊕ T'` whose extra
slices in each mode are the direct sum of the extra slices of the summands. Substituting all of
them and then restricting every mode to the base block of the first summand gives the same bound,
with `s₀ + s₁ + s₂ + (s₀' + s₁' + s₂')` in place of `s₀ + s₁ + s₂` and a modification of `T`
alone, since the extra slices of the second summand vanish on the base blocks of the first. -/

namespace OpenTanuki

open Finset

variable {m n k a s a₀ a₁ a₂ s₀ s₁ s₂ a₀' a₁' a₂' s₀' s₁' s₂' : ℕ}

/-- Case analysis on the four blocks of `Fin ((a + b) + (c + d))`. -/
private theorem fin_cases_blocks {a b c d : ℕ} {motive : Fin ((a + b) + (c + d)) → Prop}
    (h₁ : ∀ i, motive (Fin.castAdd (c + d) (Fin.castAdd b i)))
    (h₂ : ∀ i, motive (Fin.castAdd (c + d) (Fin.natAdd a i)))
    (h₃ : ∀ i, motive (Fin.natAdd (a + b) (Fin.castAdd d i)))
    (h₄ : ∀ i, motive (Fin.natAdd (a + b) (Fin.natAdd c i))) (x : Fin ((a + b) + (c + d))) :
    motive x :=
  Fin.addCases (motive := motive)
    (fun y => Fin.addCases (motive := fun y => motive (Fin.castAdd (c + d) y)) h₁ h₂ y)
    (fun y => Fin.addCases (motive := fun y => motive (Fin.natAdd (a + b) y)) h₃ h₄ y) x

namespace Tensor

section Ring

variable {R : Type*} [CommRing R]

/-- The tensor with base block `T` and extra slices `M₀`, `M₁`, and `M₂` in the three modes. Its
format is `(a₀ + s₀) × (a₁ + s₁) × (a₂ + s₂)`, each mode ordered as the base block followed by
the slice block. The entry at three base coordinates `i`, `j`, `o` is `T i j o`. The entry at the
`b`-th slice coordinate of the first mode and base coordinates `j` and `o` is `M₀ b j o`; likewise
the second mode gives the entries `M₁ b i o` and the third mode the entries `M₂ c i j`. Every
other entry has at least two slice coordinates and is zero. -/
def withSlices (T : Tensor a₀ a₁ a₂ R) (M₀ : Tensor s₀ a₁ a₂ R)
    (M₁ : Tensor s₁ a₀ a₂ R) (M₂ : Tensor s₂ a₀ a₁ R) :
    Tensor (a₀ + s₀) (a₁ + s₁) (a₂ + s₂) R :=
  fun i j o =>
    Fin.addCases (motive := fun _ => R)
      (fun i₁ => Fin.addCases (motive := fun _ => R)
        (fun j₁ => Fin.addCases (motive := fun _ => R) (fun o₁ => T i₁ j₁ o₁)
          (fun c => M₂ c i₁ j₁) o)
        (fun b => Fin.addCases (motive := fun _ => R) (fun o₁ => M₁ b i₁ o₁) (fun _ => 0) o) j)
      (fun b => Fin.addCases (motive := fun _ => R)
        (fun j₁ => Fin.addCases (motive := fun _ => R) (fun o₁ => M₀ b j₁ o₁) (fun _ => 0) o)
        (fun _ => 0) j) i

section WithSlices

variable (T : Tensor a₀ a₁ a₂ R) (M₀ : Tensor s₀ a₁ a₂ R)
  (M₁ : Tensor s₁ a₀ a₂ R) (M₂ : Tensor s₂ a₀ a₁ R)

/-- The base block of `T.withSlices M₀ M₁ M₂` is `T`. -/
@[simp] theorem withSlices_base (i : Fin a₀) (j : Fin a₁) (o : Fin a₂) :
    T.withSlices M₀ M₁ M₂ (Fin.castAdd s₀ i) (Fin.castAdd s₁ j) (Fin.castAdd s₂ o) = T i j o := by
  simp [withSlices]

/-- The extra slices of the first mode, on the base blocks of the other two modes. -/
@[simp] theorem withSlices_sliceFirst (b : Fin s₀) (j : Fin a₁) (o : Fin a₂) :
    T.withSlices M₀ M₁ M₂ (Fin.natAdd a₀ b) (Fin.castAdd s₁ j) (Fin.castAdd s₂ o) = M₀ b j o := by
  simp [withSlices]

/-- The extra slices of the second mode, on the base blocks of the other two modes. -/
@[simp] theorem withSlices_sliceSecond (i : Fin a₀) (b : Fin s₁) (o : Fin a₂) :
    T.withSlices M₀ M₁ M₂ (Fin.castAdd s₀ i) (Fin.natAdd a₁ b) (Fin.castAdd s₂ o) = M₁ b i o := by
  simp [withSlices]

/-- The extra slices of the third mode, on the base blocks of the other two modes. -/
@[simp] theorem withSlices_sliceThird (i : Fin a₀) (j : Fin a₁) (c : Fin s₂) :
    T.withSlices M₀ M₁ M₂ (Fin.castAdd s₀ i) (Fin.castAdd s₁ j) (Fin.natAdd a₂ c) = M₂ c i j := by
  simp [withSlices]

/-- Entries with slice coordinates in the first two modes vanish. -/
@[simp] theorem withSlices_natAdd_natAdd_left (b : Fin s₀) (b' : Fin s₁) (o : Fin (a₂ + s₂)) :
    T.withSlices M₀ M₁ M₂ (Fin.natAdd a₀ b) (Fin.natAdd a₁ b') o = 0 := by
  simp [withSlices]

/-- Entries with slice coordinates in the first and third modes vanish. -/
@[simp] theorem withSlices_natAdd_natAdd_outer (b : Fin s₀) (j : Fin (a₁ + s₁)) (c : Fin s₂) :
    T.withSlices M₀ M₁ M₂ (Fin.natAdd a₀ b) j (Fin.natAdd a₂ c) = 0 := by
  induction j using Fin.addCases <;> simp [withSlices]

/-- Entries with slice coordinates in the last two modes vanish. -/
@[simp] theorem withSlices_natAdd_natAdd_right (i : Fin (a₀ + s₀)) (b : Fin s₁) (c : Fin s₂) :
    T.withSlices M₀ M₁ M₂ i (Fin.natAdd a₁ b) (Fin.natAdd a₂ c) = 0 := by
  induction i using Fin.addCases <;> simp [withSlices]

end WithSlices

/-- A tensor of format `(a₀ + s₀) × (a₁ + s₁) × (a₂ + s₂)` whose entries with at least two
coordinates in slice blocks vanish is the tensor with its base block and its extra slices
restricted to the base blocks. -/
theorem eq_withSlices (X : Tensor (a₀ + s₀) (a₁ + s₁) (a₂ + s₂) R)
    (h₀₁ : ∀ b b' o, X (Fin.natAdd a₀ b) (Fin.natAdd a₁ b') o = 0)
    (h₀₂ : ∀ b j c, X (Fin.natAdd a₀ b) j (Fin.natAdd a₂ c) = 0)
    (h₁₂ : ∀ i b c, X i (Fin.natAdd a₁ b) (Fin.natAdd a₂ c) = 0) :
    X = (X.reindex (Fin.castAdd s₀) (Fin.castAdd s₁) (Fin.castAdd s₂)).withSlices
      (fun b j o => X (Fin.natAdd a₀ b) (Fin.castAdd s₁ j) (Fin.castAdd s₂ o))
      (fun b i o => X (Fin.castAdd s₀ i) (Fin.natAdd a₁ b) (Fin.castAdd s₂ o))
      (fun c i j => X (Fin.castAdd s₀ i) (Fin.castAdd s₁ j) (Fin.natAdd a₂ c)) := by
  funext i j o
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    induction o using Fin.addCases <;> simp [reindex, h₀₁, h₀₂, h₁₂]

/-- The base tensor `T` plus the terms `z₀ b ⊗₀ M₀ b`, `z₁ b ⊗₁ M₁ b`, and `z₂ c ⊗₂ M₂ c`, where
`z ⊗ᵢ M` puts the vector `z` in mode `i` and the matrix `M` in the other two modes in their order.
Its entry at `(i, j, o)` is `T i j o + ∑ b, z₀ b i * M₀ b j o + ∑ b, z₁ b j * M₁ b i o +
∑ c, z₂ c o * M₂ c i j`. -/
def addSliceTerms (T : Tensor a₀ a₁ a₂ R) (M₀ : Tensor s₀ a₁ a₂ R)
    (M₁ : Tensor s₁ a₀ a₂ R) (M₂ : Tensor s₂ a₀ a₁ R)
    (z₀ : Fin s₀ → Vec a₀ R) (z₁ : Fin s₁ → Vec a₁ R) (z₂ : Fin s₂ → Vec a₂ R) :
    Tensor a₀ a₁ a₂ R :=
  fun i j o => T i j o + ∑ b, z₀ b i * M₀ b j o + ∑ b, z₁ b j * M₁ b i o + ∑ c, z₂ c o * M₂ c i j

variable (T : Tensor a₀ a₁ a₂ R) (M₀ : Tensor s₀ a₁ a₂ R)
  (M₁ : Tensor s₁ a₀ a₂ R) (M₂ : Tensor s₂ a₀ a₁ R)
  (T' : Tensor a₀' a₁' a₂' R) (M₀' : Tensor s₀' a₁' a₂' R)
  (M₁' : Tensor s₁' a₀' a₂' R) (M₂' : Tensor s₂' a₀' a₁' R)

/-- Gathering the base blocks and the slice blocks of the two summands turns the direct sum of
two tensors with extra slices into the tensor with base `T ⊕ T'` whose extra slices in each mode
are the direct sum of the extra slices of the summands in that mode. -/
theorem directSum_withSlices_reindex :
    ((T.withSlices M₀ M₁ M₂).directSum (T'.withSlices M₀' M₁' M₂')).reindex
        (shuffleIndex a₀ a₀' s₀ s₀') (shuffleIndex a₁ a₁' s₁ s₁') (shuffleIndex a₂ a₂' s₂ s₂') =
      (T.directSum T').withSlices (M₀.directSum M₀') (M₁.directSum M₁') (M₂.directSum M₂') := by
  funext i j o
  induction i using fin_cases_blocks <;> induction j using fin_cases_blocks <;>
    induction o using fin_cases_blocks <;>
    simp [reindex, shuffleIndex, directSum]

/-- Restricting every mode to the base block of the first summand turns a modification of the base
`T ⊕ T'` by the extra slices of both summands into a modification of `T` by its own extra
slices. -/
theorem addSliceTerms_directSum_reindex_left (z₀ : Fin (s₀ + s₀') → Vec (a₀ + a₀') R)
    (z₁ : Fin (s₁ + s₁') → Vec (a₁ + a₁') R) (z₂ : Fin (s₂ + s₂') → Vec (a₂ + a₂') R) :
    ((T.directSum T').addSliceTerms (M₀.directSum M₀') (M₁.directSum M₁') (M₂.directSum M₂')
        z₀ z₁ z₂).reindex (Fin.castAdd a₀') (Fin.castAdd a₁') (Fin.castAdd a₂') =
      T.addSliceTerms M₀ M₁ M₂ (fun b i => z₀ (Fin.castAdd s₀' b) (Fin.castAdd a₀' i))
        (fun b j => z₁ (Fin.castAdd s₁' b) (Fin.castAdd a₁' j))
        (fun c o => z₂ (Fin.castAdd s₂' c) (Fin.castAdd a₂' o)) := by
  funext i j o
  simp [reindex, addSliceTerms, Fin.sum_univ_add, directSum]

end Ring

end Tensor

section Field

variable {F : Type*} [Field F]

/-- Restriction of functions of two arguments to selected arguments, as a linear map. -/
private def restrictLinear {ι κ ι' κ' : Type*} (f : ι' → ι) (g : κ' → κ) :
    (ι → κ → F) →ₗ[F] (ι' → κ' → F) where
  toFun Y := fun x y => Y (f x) (g y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] private theorem restrictLinear_apply {ι κ ι' κ' : Type*} (f : ι' → ι) (g : κ' → κ)
    (Y : ι → κ → F) (x : ι') (y : κ') : restrictLinear f g Y x y = Y (f x) (g y) := rfl

/-- Exchange of the two arguments of functions of two arguments, as a linear map. -/
private def swapLinear (ι κ : Type*) : (ι → κ → F) →ₗ[F] (κ → ι → F) where
  toFun Y := fun x y => Y y x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-! Substitution of independent slices in one mode. -/

/-- Substitution of independent slices in the first mode. Let `X` be a tensor whose first mode is
split into a base block of size `a` and a slice block of size `s`, and suppose that the `s`
first-mode slices `X (Fin.natAdd a b)` of the slice block are linearly independent. Then some
vectors `z b` of length `a` satisfy `tensorRank Y + s ≤ tensorRank X`, where `Y` is the tensor of
format `a × n × k` with entries `X (Fin.castAdd s i) j o + ∑ b, z b i * X (Fin.natAdd a b) j o`.
The slices of the slice block need not be supported in the other base blocks. -/
theorem exists_independentSlicesSubstitution_first (X : Tensor (a + s) n k F)
    (hX : LinearIndependent F (fun b => X (Fin.natAdd a b))) :
    ∃ z : Fin s → Vec a F,
      tensorRank (fun i j o => X (Fin.castAdd s i) j o + ∑ b, z b i * X (Fin.natAdd a b) j o :
        Tensor a n k F) + s ≤ tensorRank X := by
  obtain ⟨P, hP, h⟩ := exists_blockSubstitution X
  have hρ : (X.reindex (Fin.natAdd a) id id).flatFirst.rank = s :=
    (linearIndependent_slicesFirst_iff (X.reindex (Fin.natAdd a) id id)).mp hX
  refine ⟨fun b i => P i (Fin.natAdd a b), ?_⟩
  have e : Tensor.mapFirst P X = fun i j o =>
      X (Fin.castAdd s i) j o + ∑ b, P i (Fin.natAdd a b) * X (Fin.natAdd a b) j o := by
    funext i j o
    simp [Tensor.mapFirst, Fin.sum_univ_add, hP]
  rw [e, hρ] at h
  exact h

/-- Substitution of independent slices in the second mode. Let `X` be a tensor whose second mode
is split into a base block of size `a` and a slice block of size `s`, and suppose that the `s`
second-mode slices `fun i o => X i (Fin.natAdd a b) o` of the slice block are linearly
independent. Then some vectors `z b` of length `a` satisfy `tensorRank Y + s ≤ tensorRank X`,
where `Y` is the tensor of format `m × a × k` with entries
`X i (Fin.castAdd s j) o + ∑ b, z b j * X i (Fin.natAdd a b) o`. -/
theorem exists_independentSlicesSubstitution_second (X : Tensor m (a + s) k F)
    (hX : LinearIndependent F (fun b i o => X i (Fin.natAdd a b) o)) :
    ∃ z : Fin s → Vec a F,
      tensorRank (fun i j o => X i (Fin.castAdd s j) o + ∑ b, z b j * X i (Fin.natAdd a b) o :
        Tensor m a k F) + s ≤ tensorRank X := by
  have hX' : LinearIndependent F (fun b => X.cycle (Fin.natAdd a b)) :=
    LinearIndependent.of_comp (swapLinear (Fin k) (Fin m)) hX
  obtain ⟨z, hz⟩ := exists_independentSlicesSubstitution_first X.cycle hX'
  refine ⟨z, ?_⟩
  have e : (fun i j o => X i (Fin.castAdd s j) o + ∑ b, z b j * X i (Fin.natAdd a b) o :
      Tensor m a k F) = Tensor.cycle (Tensor.cycle (fun j o i =>
        X.cycle (Fin.castAdd s j) o i + ∑ b, z b j * X.cycle (Fin.natAdd a b) o i :
          Tensor a k m F)) := rfl
  rw [e, tensorRank_cycle, tensorRank_cycle]
  have := tensorRank_cycle X
  omega

/-- Substitution of independent slices in the third mode. Let `X` be a tensor whose third mode is
split into a base block of size `a` and a slice block of size `s`, and suppose that the `s`
third-mode slices `fun i j => X i j (Fin.natAdd a c)` of the slice block are linearly
independent. Then some vectors `z c` of length `a` satisfy `tensorRank Y + s ≤ tensorRank X`,
where `Y` is the tensor of format `m × n × a` with entries
`X i j (Fin.castAdd s o) + ∑ c, z c o * X i j (Fin.natAdd a c)`. -/
theorem exists_independentSlicesSubstitution_third (X : Tensor m n (a + s) F)
    (hX : LinearIndependent F (fun c i j => X i j (Fin.natAdd a c))) :
    ∃ z : Fin s → Vec a F,
      tensorRank (fun i j o => X i j (Fin.castAdd s o) + ∑ c, z c o * X i j (Fin.natAdd a c) :
        Tensor m n a F) + s ≤ tensorRank X := by
  obtain ⟨z, hz⟩ := exists_independentSlicesSubstitution_first X.cycle.cycle hX
  refine ⟨z, ?_⟩
  have e : (fun i j o => X i j (Fin.castAdd s o) + ∑ c, z c o * X i j (Fin.natAdd a c) :
      Tensor m n a F) = Tensor.cycle (fun o i j =>
        X.cycle.cycle (Fin.castAdd s o) i j + ∑ c, z c o * X.cycle.cycle (Fin.natAdd a c) i j :
          Tensor a m n F) := rfl
  rw [e, tensorRank_cycle]
  have := tensorRank_cycle X
  have := tensorRank_cycle X.cycle
  omega

/-! Substitution in all three modes. -/

/-- Substitution in all three modes. Let `T` be a tensor of format `a₀ × a₁ × a₂`, and let `M₀`,
`M₁`, and `M₂` be linearly independent lists of `s₀`, `s₁`, and `s₂` extra slices for the three
modes. Then some vectors `z₀ b`, `z₁ b`, and `z₂ c` in the base blocks of the three modes satisfy
`s₀ + s₁ + s₂ + tensorRank (T.addSliceTerms M₀ M₁ M₂ z₀ z₁ z₂) ≤
tensorRank (T.withSlices M₀ M₁ M₂)`. -/
theorem exists_threeModeSubstitution (T : Tensor a₀ a₁ a₂ F)
    (M₀ : Tensor s₀ a₁ a₂ F) (M₁ : Tensor s₁ a₀ a₂ F)
    (M₂ : Tensor s₂ a₀ a₁ F) (h₀ : LinearIndependent F M₀)
    (h₁ : LinearIndependent F M₁) (h₂ : LinearIndependent F M₂) :
    ∃ (z₀ : Fin s₀ → Vec a₀ F) (z₁ : Fin s₁ → Vec a₁ F) (z₂ : Fin s₂ → Vec a₂ F),
      s₀ + s₁ + s₂ + tensorRank (T.addSliceTerms M₀ M₁ M₂ z₀ z₁ z₂) ≤
        tensorRank (T.withSlices M₀ M₁ M₂) := by
  set X : Tensor (a₀ + s₀) (a₁ + s₁) (a₂ + s₂) F := T.withSlices M₀ M₁ M₂ with hX
  -- the first mode
  have hX₀ : LinearIndependent F (fun b => X (Fin.natAdd a₀ b)) := by
    refine LinearIndependent.of_comp (restrictLinear (Fin.castAdd s₁) (Fin.castAdd s₂)) ?_
    convert h₀ using 1
    funext b j o
    simp [hX]
  obtain ⟨z₀, hz₀⟩ := exists_independentSlicesSubstitution_first X hX₀
  set X₁ : Tensor a₀ (a₁ + s₁) (a₂ + s₂) F := fun i j o =>
    X (Fin.castAdd s₀ i) j o + ∑ b, z₀ b i * X (Fin.natAdd a₀ b) j o with hX₁
  -- the second mode
  have hX₁i : LinearIndependent F (fun b i o => X₁ i (Fin.natAdd a₁ b) o) := by
    refine LinearIndependent.of_comp (restrictLinear id (Fin.castAdd s₂)) ?_
    convert h₁ using 1
    funext b i o
    simp [hX₁, hX]
  obtain ⟨z₁, hz₁⟩ := exists_independentSlicesSubstitution_second X₁ hX₁i
  set X₂ : Tensor a₀ a₁ (a₂ + s₂) F := fun i j o =>
    X₁ i (Fin.castAdd s₁ j) o + ∑ b, z₁ b j * X₁ i (Fin.natAdd a₁ b) o with hX₂
  -- the third mode
  have hX₂i : LinearIndependent F (fun c i j => X₂ i j (Fin.natAdd a₂ c)) := by
    convert h₂ using 1
    funext c i j
    simp [hX₂, hX₁, hX]
  obtain ⟨z₂, hz₂⟩ := exists_independentSlicesSubstitution_third X₂ hX₂i
  refine ⟨z₀, z₁, z₂, ?_⟩
  have e : (fun i j o => X₂ i j (Fin.castAdd s₂ o) + ∑ c, z₂ c o * X₂ i j (Fin.natAdd a₂ c) :
      Tensor a₀ a₁ a₂ F) = T.addSliceTerms M₀ M₁ M₂ z₀ z₁ z₂ := by
    funext i j o
    simp [hX₂, hX₁, hX, Tensor.addSliceTerms, add_assoc]
  rw [e] at hz₂
  omega

/-- Substitution in all three modes, as a bound. Let `T` be a tensor with linearly independent
lists `M₀`, `M₁`, and `M₂` of extra slices, of lengths `s₀`, `s₁`, and `s₂`, and let `L` be a
natural number. Suppose that every modification `T.addSliceTerms M₀ M₁ M₂ z₀ z₁ z₂` has rank at
least `L`. Then the rank of `T.withSlices M₀ M₁ M₂` is at least `s₀ + s₁ + s₂ + L`. -/
theorem add_le_tensorRank_withSlices (T : Tensor a₀ a₁ a₂ F)
    (M₀ : Tensor s₀ a₁ a₂ F) (M₁ : Tensor s₁ a₀ a₂ F)
    (M₂ : Tensor s₂ a₀ a₁ F) (h₀ : LinearIndependent F M₀)
    (h₁ : LinearIndependent F M₁) (h₂ : LinearIndependent F M₂) {L : ℕ}
    (hL : ∀ z₀ z₁ z₂, L ≤ tensorRank (T.addSliceTerms M₀ M₁ M₂ z₀ z₁ z₂)) :
    s₀ + s₁ + s₂ + L ≤ tensorRank (T.withSlices M₀ M₁ M₂) := by
  obtain ⟨z₀, z₁, z₂, h⟩ := exists_threeModeSubstitution T M₀ M₁ M₂ h₀ h₁ h₂
  have := hL z₀ z₁ z₂
  omega

/-- Substitution in all three modes, with the minimum over modifications. Let `T` be a tensor with
linearly independent lists `M₀`, `M₁`, and `M₂` of extra slices, of lengths `s₀`, `s₁`, and `s₂`.
Then the rank of `T.withSlices M₀ M₁ M₂` is at least `s₀ + s₁ + s₂` plus the least rank of a
modification `T.addSliceTerms M₀ M₁ M₂ z₀ z₁ z₂` over all vectors `z₀`, `z₁`, and `z₂`. -/
theorem add_iInf_le_tensorRank_withSlices (T : Tensor a₀ a₁ a₂ F)
    (M₀ : Tensor s₀ a₁ a₂ F) (M₁ : Tensor s₁ a₀ a₂ F)
    (M₂ : Tensor s₂ a₀ a₁ F) (h₀ : LinearIndependent F M₀)
    (h₁ : LinearIndependent F M₁) (h₂ : LinearIndependent F M₂) :
    s₀ + s₁ + s₂ + ⨅ z : (Fin s₀ → Vec a₀ F) × (Fin s₁ → Vec a₁ F) × (Fin s₂ → Vec a₂ F),
        tensorRank (T.addSliceTerms M₀ M₁ M₂ z.1 z.2.1 z.2.2) ≤
      tensorRank (T.withSlices M₀ M₁ M₂) := by
  obtain ⟨z₀, z₁, z₂, h⟩ := exists_threeModeSubstitution T M₀ M₁ M₂ h₀ h₁ h₂
  have h' : (⨅ z : (Fin s₀ → Vec a₀ F) × (Fin s₁ → Vec a₁ F) × (Fin s₂ → Vec a₂ F),
      tensorRank (T.addSliceTerms M₀ M₁ M₂ z.1 z.2.1 z.2.2)) ≤
        tensorRank (T.addSliceTerms M₀ M₁ M₂ z₀ z₁ z₂) :=
    ciInf_le (OrderBot.bddBelow _) (z₀, z₁, z₂)
  exact (Nat.add_le_add_left h' _).trans h

/-! Substitution in a direct sum. -/

/-- Let `M` and `M'` be tensors whose first-mode slices are linearly independent. Then the
first-mode slices of their direct sum `M ⊕ M'` are linearly independent. -/
theorem linearIndependent_directSum {p p' c c' d d' : ℕ} {M : Tensor p c d F}
    {M' : Tensor p' c' d' F} (h : LinearIndependent F M) (h' : LinearIndependent F M') :
    LinearIndependent F (M.directSum M') := by
  rw [Fintype.linearIndependent_iff] at h h' ⊢
  intro g hg
  have hl : ∑ b, g (Fin.castAdd p' b) • M b = 0 := by
    funext j o
    have e := congrFun (congrFun hg (Fin.castAdd c' j)) (Fin.castAdd d' o)
    simpa [Fin.sum_univ_add, Tensor.directSum, Finset.sum_apply] using e
  have hr : ∑ b, g (Fin.natAdd p b) • M' b = 0 := by
    funext j o
    have e := congrFun (congrFun hg (Fin.natAdd c j)) (Fin.natAdd d o)
    simpa [Fin.sum_univ_add, Tensor.directSum, Finset.sum_apply] using e
  intro b
  induction b using Fin.addCases with
  | left b => exact h _ hl b
  | right b => exact h' _ hr b

/-- Substitution in a direct sum, projected onto the first summand. Let `T` and `T'` be tensors
with linearly independent lists of extra slices `M₀`, `M₁`, `M₂` and `M₀'`, `M₁'`, `M₂'`, of
lengths `s₀`, `s₁`, `s₂` and `s₀'`, `s₁'`, `s₂'`. Then some vectors `z₀ b`, `z₁ b`, and `z₂ c` in
the base blocks of `T` satisfy `s₀ + s₁ + s₂ + (s₀' + s₁' + s₂') +
tensorRank (T.addSliceTerms M₀ M₁ M₂ z₀ z₁ z₂) ≤ tensorRank (X ⊕ X')`, where
`X = T.withSlices M₀ M₁ M₂` and `X' = T'.withSlices M₀' M₁' M₂'`. -/
theorem exists_threeModeSubstitution_directSum_left (T : Tensor a₀ a₁ a₂ F)
    (M₀ : Tensor s₀ a₁ a₂ F) (M₁ : Tensor s₁ a₀ a₂ F)
    (M₂ : Tensor s₂ a₀ a₁ F) (T' : Tensor a₀' a₁' a₂' F)
    (M₀' : Tensor s₀' a₁' a₂' F) (M₁' : Tensor s₁' a₀' a₂' F)
    (M₂' : Tensor s₂' a₀' a₁' F) (h₀ : LinearIndependent F M₀)
    (h₁ : LinearIndependent F M₁) (h₂ : LinearIndependent F M₂) (h₀' : LinearIndependent F M₀')
    (h₁' : LinearIndependent F M₁') (h₂' : LinearIndependent F M₂') :
    ∃ (z₀ : Fin s₀ → Vec a₀ F) (z₁ : Fin s₁ → Vec a₁ F) (z₂ : Fin s₂ → Vec a₂ F),
      s₀ + s₁ + s₂ + (s₀' + s₁' + s₂') + tensorRank (T.addSliceTerms M₀ M₁ M₂ z₀ z₁ z₂) ≤
        tensorRank ((T.withSlices M₀ M₁ M₂).directSum (T'.withSlices M₀' M₁' M₂')) := by
  obtain ⟨z₀, z₁, z₂, h⟩ := exists_threeModeSubstitution (T.directSum T') (M₀.directSum M₀')
    (M₁.directSum M₁') (M₂.directSum M₂') (linearIndependent_directSum h₀ h₀')
    (linearIndependent_directSum h₁ h₁') (linearIndependent_directSum h₂ h₂')
  refine ⟨fun b i => z₀ (Fin.castAdd s₀' b) (Fin.castAdd a₀' i),
    fun b j => z₁ (Fin.castAdd s₁' b) (Fin.castAdd a₁' j),
    fun c o => z₂ (Fin.castAdd s₂' c) (Fin.castAdd a₂' o), ?_⟩
  have hshuffle := tensorRank_reindex_le
    ((T.withSlices M₀ M₁ M₂).directSum (T'.withSlices M₀' M₁' M₂'))
    (Tensor.shuffleIndex a₀ a₀' s₀ s₀') (Tensor.shuffleIndex a₁ a₁' s₁ s₁')
    (Tensor.shuffleIndex a₂ a₂' s₂ s₂')
  rw [Tensor.directSum_withSlices_reindex] at hshuffle
  have hproj := tensorRank_reindex_le ((T.directSum T').addSliceTerms (M₀.directSum M₀')
    (M₁.directSum M₁') (M₂.directSum M₂') z₀ z₁ z₂) (Fin.castAdd a₀') (Fin.castAdd a₁')
    (Fin.castAdd a₂')
  rw [Tensor.addSliceTerms_directSum_reindex_left] at hproj
  omega

/-- Substitution in a direct sum, projected onto the second summand. Let `T` and `T'` be tensors
with linearly independent lists of extra slices `M₀`, `M₁`, `M₂` and `M₀'`, `M₁'`, `M₂'`, of
lengths `s₀`, `s₁`, `s₂` and `s₀'`, `s₁'`, `s₂'`. Then some vectors `z₀ b`, `z₁ b`, and `z₂ c` in
the base blocks of `T'` satisfy `s₀ + s₁ + s₂ + (s₀' + s₁' + s₂') +
tensorRank (T'.addSliceTerms M₀' M₁' M₂' z₀ z₁ z₂) ≤ tensorRank (X ⊕ X')`, where
`X = T.withSlices M₀ M₁ M₂` and `X' = T'.withSlices M₀' M₁' M₂'`. -/
theorem exists_threeModeSubstitution_directSum_right (T : Tensor a₀ a₁ a₂ F)
    (M₀ : Tensor s₀ a₁ a₂ F) (M₁ : Tensor s₁ a₀ a₂ F)
    (M₂ : Tensor s₂ a₀ a₁ F) (T' : Tensor a₀' a₁' a₂' F)
    (M₀' : Tensor s₀' a₁' a₂' F) (M₁' : Tensor s₁' a₀' a₂' F)
    (M₂' : Tensor s₂' a₀' a₁' F) (h₀ : LinearIndependent F M₀)
    (h₁ : LinearIndependent F M₁) (h₂ : LinearIndependent F M₂) (h₀' : LinearIndependent F M₀')
    (h₁' : LinearIndependent F M₁') (h₂' : LinearIndependent F M₂') :
    ∃ (z₀ : Fin s₀' → Vec a₀' F) (z₁ : Fin s₁' → Vec a₁' F) (z₂ : Fin s₂' → Vec a₂' F),
      s₀ + s₁ + s₂ + (s₀' + s₁' + s₂') + tensorRank (T'.addSliceTerms M₀' M₁' M₂' z₀ z₁ z₂) ≤
        tensorRank ((T.withSlices M₀ M₁ M₂).directSum (T'.withSlices M₀' M₁' M₂')) := by
  obtain ⟨z₀, z₁, z₂, h⟩ := exists_threeModeSubstitution_directSum_left T' M₀' M₁' M₂' T M₀ M₁ M₂
    h₀' h₁' h₂' h₀ h₁ h₂
  refine ⟨z₀, z₁, z₂, ?_⟩
  rw [tensorRank_directSum_comm] at h
  omega

/-- The joint bound for a direct sum, projected onto the first summand. Let `T` and `T'` be tensors
with linearly independent lists of extra slices of lengths `s₀`, `s₁`, `s₂` and `s₀'`, `s₁'`,
`s₂'`, and let `L` be a natural number. Suppose that every modification
`T.addSliceTerms M₀ M₁ M₂ z₀ z₁ z₂` of the first base tensor has rank at least `L`. Then the
direct sum `T.withSlices M₀ M₁ M₂ ⊕ T'.withSlices M₀' M₁' M₂'` has rank at least
`s₀ + s₁ + s₂ + (s₀' + s₁' + s₂') + L`. -/
theorem add_le_tensorRank_directSum_withSlices_left (T : Tensor a₀ a₁ a₂ F)
    (M₀ : Tensor s₀ a₁ a₂ F) (M₁ : Tensor s₁ a₀ a₂ F)
    (M₂ : Tensor s₂ a₀ a₁ F) (T' : Tensor a₀' a₁' a₂' F)
    (M₀' : Tensor s₀' a₁' a₂' F) (M₁' : Tensor s₁' a₀' a₂' F)
    (M₂' : Tensor s₂' a₀' a₁' F) (h₀ : LinearIndependent F M₀)
    (h₁ : LinearIndependent F M₁) (h₂ : LinearIndependent F M₂) (h₀' : LinearIndependent F M₀')
    (h₁' : LinearIndependent F M₁') (h₂' : LinearIndependent F M₂') {L : ℕ}
    (hL : ∀ z₀ z₁ z₂, L ≤ tensorRank (T.addSliceTerms M₀ M₁ M₂ z₀ z₁ z₂)) :
    s₀ + s₁ + s₂ + (s₀' + s₁' + s₂') + L ≤
      tensorRank ((T.withSlices M₀ M₁ M₂).directSum (T'.withSlices M₀' M₁' M₂')) := by
  obtain ⟨z₀, z₁, z₂, h⟩ := exists_threeModeSubstitution_directSum_left T M₀ M₁ M₂ T' M₀' M₁' M₂'
    h₀ h₁ h₂ h₀' h₁' h₂'
  have := hL z₀ z₁ z₂
  omega

/-- The joint bound for a direct sum, projected onto the second summand. Let `T` and `T'` be
tensors with linearly independent lists of extra slices of lengths `s₀`, `s₁`, `s₂` and `s₀'`,
`s₁'`, `s₂'`, and let `L` be a natural number. Suppose that every modification
`T'.addSliceTerms M₀' M₁' M₂' z₀ z₁ z₂` of the second base tensor has rank at least `L`. Then the
direct sum `T.withSlices M₀ M₁ M₂ ⊕ T'.withSlices M₀' M₁' M₂'` has rank at least
`s₀ + s₁ + s₂ + (s₀' + s₁' + s₂') + L`. -/
theorem add_le_tensorRank_directSum_withSlices_right (T : Tensor a₀ a₁ a₂ F)
    (M₀ : Tensor s₀ a₁ a₂ F) (M₁ : Tensor s₁ a₀ a₂ F)
    (M₂ : Tensor s₂ a₀ a₁ F) (T' : Tensor a₀' a₁' a₂' F)
    (M₀' : Tensor s₀' a₁' a₂' F) (M₁' : Tensor s₁' a₀' a₂' F)
    (M₂' : Tensor s₂' a₀' a₁' F) (h₀ : LinearIndependent F M₀)
    (h₁ : LinearIndependent F M₁) (h₂ : LinearIndependent F M₂) (h₀' : LinearIndependent F M₀')
    (h₁' : LinearIndependent F M₁') (h₂' : LinearIndependent F M₂') {L : ℕ}
    (hL : ∀ z₀ z₁ z₂, L ≤ tensorRank (T'.addSliceTerms M₀' M₁' M₂' z₀ z₁ z₂)) :
    s₀ + s₁ + s₂ + (s₀' + s₁' + s₂') + L ≤
      tensorRank ((T.withSlices M₀ M₁ M₂).directSum (T'.withSlices M₀' M₁' M₂')) := by
  obtain ⟨z₀, z₁, z₂, h⟩ := exists_threeModeSubstitution_directSum_right T M₀ M₁ M₂ T' M₀' M₁' M₂'
    h₀ h₁ h₂ h₀' h₁' h₂'
  have := hL z₀ z₁ z₂
  omega

end Field

end OpenTanuki
