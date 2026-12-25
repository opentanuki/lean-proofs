import OpenTanuki.Additivity.ExplicitPair.Parameters

/-!
# The explicit pair: naturality under ring homomorphisms

The construction is built from sums and products of the parameters, so it commutes with every
ring homomorphism `f : R → S`. Apply `f` to every parameter and to every entry of the placement.
Then the tensor built from the images is the image of the tensor. The integral placement is
built from integers alone, so `f` sends it to the integral placement over `S`. In particular, the
integer tensors of the explicit pair, cast to a commutative ring `K`, are `12!² · D_*` times the
tensors built over `K` from the cast parameters with the integral placement over `K`, where
`D_* = ∏_{j ≤ 12} j!`.
-/

namespace OpenTanuki.Additivity.ExplicitPair

open Finset Matrix

variable {R S' : Type*} [CommRing R] [CommRing S'] (f : R →+* S')

/-! ## Images of vectors and tensors -/

/-- The image of a vector under a ring homomorphism, coordinate by coordinate. -/
def vmap {n : ℕ} (v : Vec n R) : Vec n S' := fun i => f (v i)

/-- The image of a tensor under a ring homomorphism, entry by entry. -/
def tmap {m n k : ℕ} (T : Tensor m n k R) : Tensor m n k S' := fun i j o => f (T i j o)

section Lemmas

variable {a b n m k : ℕ}

/-- The coordinates of the image of a vector are the images of its coordinates. -/
@[simp] theorem vmap_apply (v : Vec n R) (i : Fin n) : vmap f v i = f (v i) := rfl

/-- The image of a concatenation of two vectors is the concatenation of their images. -/
theorem vmap_append (x : Vec a R) (y : Vec b R) :
    vmap f (Fin.append x y) = Fin.append (vmap f x) (vmap f y) := by
  funext i
  induction i using Fin.addCases <;> simp

/-- The image of the zero vector is zero. -/
theorem vmap_zero : vmap f (0 : Vec n R) = 0 := by
  funext i
  simp

/-- The image of a sum of vectors is the sum of their images. -/
theorem vmap_add (v w : Vec n R) : vmap f (v + w) = vmap f v + vmap f w := by
  funext i
  simp

/-- The image of the negative of a vector is the negative of its image. -/
theorem vmap_neg (v : Vec n R) : vmap f (-v) = -vmap f v := by
  funext i
  simp

/-- The image of a difference of vectors is the difference of their images. -/
theorem vmap_sub (v w : Vec n R) : vmap f (v - w) = vmap f v - vmap f w := by
  funext i
  simp

/-- The image of `c v` is `f c` times the image of `v`. -/
theorem vmap_smul (c : R) (v : Vec n R) : vmap f (c • v) = f c • vmap f v := by
  funext i
  simp

/-- The image of a finite sum of vectors is the sum of their images. -/
theorem vmap_sum {ι : Type*} (s : Finset ι) (v : ι → Vec n R) :
    vmap f (∑ x ∈ s, v x) = ∑ x ∈ s, vmap f (v x) := by
  funext i
  simp [Finset.sum_apply, map_sum]

/-- A ring homomorphism fixes every coordinate vector. -/
theorem vmap_single (b : Fin n) : vmap f (Pi.single b (1 : R)) = Pi.single b 1 := by
  funext i
  by_cases h : i = b
  · subst h
    simp
  · simp [h]

/-- The image of `A v` is the image of the matrix `A` applied to the image of `v`. -/
theorem vmap_mulVec (A : Matrix (Fin m) (Fin n) R) (v : Vec n R) :
    vmap f (A *ᵥ v) = A.map f *ᵥ vmap f v := by
  funext i
  exact RingHom.map_mulVec f A v i

/-- Taking images commutes with selecting coordinates. -/
theorem vmap_comp (v : Vec n R) (g : Fin m → Fin n) : vmap f (v ∘ g) = vmap f v ∘ g := rfl

/-- The image of a sum of tensors is the sum of their images. -/
theorem tmap_add (T T' : Tensor m n k R) : tmap f (T + T') = tmap f T + tmap f T' := by
  funext i j o
  simp [tmap]

/-- The image of `c T` is `f c` times the image of `T`. -/
theorem tmap_smul (c : R) (T : Tensor m n k R) : tmap f (c • T) = f c • tmap f T := by
  funext i j o
  simp [tmap]

/-- The image of a finite sum of tensors is the sum of their images. -/
theorem tmap_sum {ι : Type*} (s : Finset ι) (T : ι → Tensor m n k R) :
    tmap f (∑ x ∈ s, T x) = ∑ x ∈ s, tmap f (T x) := by
  funext i j o
  simp [tmap, Finset.sum_apply, map_sum]

/-- The image of a pure tensor is the pure tensor of the images of its factors. -/
theorem tmap_pure (x : Vec m R) (y : Vec n R) (z : Vec k R) :
    tmap f (Tensor.pure x y z) = Tensor.pure (vmap f x) (vmap f y) (vmap f z) := by
  funext i j o
  simp [tmap, Tensor.pure]

/-- Taking images commutes with exchanging the first two modes. -/
theorem tmap_swap (T : Tensor m n k R) : tmap f T.swap = (tmap f T).swap := rfl

/-- Taking images commutes with cycling the modes. -/
theorem tmap_cycle (T : Tensor m n k R) : tmap f T.cycle = (tmap f T).cycle := rfl

/-- The image of a vector assembled from four blocks is assembled from the images of the blocks. -/
theorem vmap_blocks {c d : ℕ} (x : Vec a R) (l : Vec b R) (u : Vec c R) (v : Vec d R) :
    vmap f (blocks x l u v) = blocks (vmap f x) (vmap f l) (vmap f u) (vmap f v) := by
  simp only [blocks, vmap_append]

/-- A ring homomorphism fixes the label vectors of the matrices `B_b`. -/
theorem vmap_labelB {t p : ℕ} (b : Fin t) : vmap f (labelB b : Vec (t + p) R) = labelB b := by
  simp only [labelB, vmap_append, vmap_single, vmap_zero]

/-- A ring homomorphism fixes the label vectors of the matrices `D_gc`. -/
theorem vmap_labelD {t p u : ℕ} (g : Fin p) (c : Fin u) :
    vmap f (labelD g c : Vec (t + p * u) R) = labelD g c := by
  simp only [labelD, vmap_append, vmap_single, vmap_zero]

/-- A ring homomorphism fixes the matrix `Q` with entries `(c + 1)^d`. -/
theorem localQ_map (u n : ℕ) : (localQ u n : Matrix (Fin u) (Fin n) R).map f = localQ u n := by
  ext c d
  simp [localQ]

/-- The image of a mixed slice is the mixed slice of the images of its factors. -/
theorem mixedSlice_map {q p a' b' : ℕ} (y : Fin q → Vec p R) (xj : Fin q → Vec a' R)
    (xk : Fin q → Vec b' R) (g : Fin p) :
    (mixedSlice y xj xk g).map f =
      mixedSlice (fun h => vmap f (y h)) (fun h => vmap f (xj h)) (fun h => vmap f (xk h)) g := by
  ext β γ
  simp [mixedSlice, map_sum]

/-- The image of the first factor of `D_gc` is the first factor built from the images of the
parameters, provided the placement of the base commutes with the homomorphism. -/
theorem vmap_leftD {p t u n a' dJ : ℕ} (baseJ : Vec a' R → Vec dJ R)
    (baseJ' : Vec a' S' → Vec dJ S') (hbase : ∀ x, vmap f (baseJ x) = baseJ' (vmap f x))
    (W : Fin p → Matrix (Fin a') (Fin n) R) (Q : Matrix (Fin u) (Fin n) R)
    (V : Matrix (Fin t) (Fin p) R) (M : Matrix (Fin t) (Fin u) R) (F : Fin t → Vec dJ R)
    (g : Fin p) (c : Fin u) :
    vmap f (leftD baseJ W Q V M F g c) =
      leftD baseJ' (fun g => (W g).map f) (Q.map f) (V.map f) (M.map f) (fun b => vmap f (F b))
        g c := by
  simp only [leftD, vmap_add, vmap_sum, vmap_smul, hbase, vmap_mulVec, map_mul, Matrix.map_apply]
  rfl

/-- The image of the terms of an attachment is built from the images of their factors. -/
theorem tmap_localTerms {t p u dI dJ dK : ℕ} (labB : Fin t → Vec dI R)
    (labD : Fin p → Fin u → Vec dI R) (leftB : Fin t → Vec dJ R) (leftD' : Fin p → Fin u → Vec dJ R)
    (rightB : Fin t → Vec dK R) (rightD : Fin u → Vec dK R) :
    tmap f (localTerms labB labD leftB leftD' rightB rightD) =
      localTerms (fun b => vmap f (labB b)) (fun g c => vmap f (labD g c))
        (fun b => vmap f (leftB b)) (fun g c => vmap f (leftD' g c))
        (fun b => vmap f (rightB b)) (fun c => vmap f (rightD c)) := by
  simp only [localTerms, tmap_add, tmap_sum, tmap_pure]

end Lemmas

/-! ## Images of parameters and placements -/

namespace Params

variable {S : Shape}

/-- The image of the parameters under a ring homomorphism `f`: `f` is applied to every core
factor, to every signature matrix and to every matrix `M`. -/
def map (P : Params S R) : Params S S' where
  x s i h := vmap f (P.x s i h)
  V i := (P.V i).map f
  M₀ := P.M₀.map f
  M₁ := P.M₁.map f
  M₂ := P.M₂.map f

end Params

namespace Placement

variable {S : Shape}

/-- The image of a placement under a ring homomorphism `f`: `f` is applied to the scale and to
every entry of the three coordinate changes. -/
def map (L : Placement S R) : Placement S S' where
  scale := f L.scale
  Φ₀ := L.Φ₀.map f
  Φ₁ := L.Φ₁.map f
  Φ₂ := L.Φ₂.map f

end Placement

namespace Params

variable {S : Shape} (P : Params S R) (L : Placement S R)

/-- The mixed slices of attachment 0 built from the images of the parameters are the images of
the mixed slices. -/
theorem map_W₀ (s : Fin 2) (g : Fin (S.n 0)) : (P.map f).W₀ s g = (P.W₀ s g).map f := by
  simp only [W₀, mixedSlice_map]
  rfl

/-- The mixed slices of attachment 1 built from the images of the parameters are the images of
the mixed slices. -/
theorem map_W₁ (s : Fin 2) (g : Fin (S.n 1)) : (P.map f).W₁ s g = (P.W₁ s g).map f := by
  simp only [W₁, mixedSlice_map]
  rfl

/-- The mixed slices of attachment 2 built from the images of the parameters are the images of
the mixed slices. -/
theorem map_W₂ (s : Fin 2) (g : Fin (S.n 2)) : (P.map f).W₂ s g = (P.W₂ s g).map f := by
  simp only [W₂, mixedSlice_map]
  rfl

private theorem vmap_base₀ (v : Vec (S.n 0) R) : vmap f (S.base₀ v) = S.base₀ (vmap f v) := by
  simp only [Shape.base₀, baseVec, vmap_blocks, vmap_zero]

private theorem vmap_base₁ (v : Vec (S.n 1) R) : vmap f (S.base₁ v) = S.base₁ (vmap f v) := by
  simp only [Shape.base₁, baseVec, vmap_blocks, vmap_zero]

private theorem vmap_base₂ (v : Vec (S.n 2) R) : vmap f (S.base₂ v) = S.base₂ (vmap f v) := by
  simp only [Shape.base₂, baseVec, vmap_blocks, vmap_zero]

private theorem vmap_F₀ (b : Fin (S.t 0)) : vmap f (S.F₀ b : Vec S.dim₂ R) = S.F₀ b := by
  simp only [Shape.F₀, firstVec, vmap_blocks, vmap_zero, vmap_append, vmap_single]

private theorem vmap_F₁ (b : Fin (S.t 1)) : vmap f (S.F₁ b : Vec S.dim₂ R) = S.F₁ b := by
  simp only [Shape.F₁, firstVec, vmap_blocks, vmap_zero, vmap_append, vmap_single]

private theorem vmap_F₂ (b : Fin (S.t 2)) : vmap f (S.F₂ b : Vec S.dim₀ R) = S.F₂ b := by
  simp only [Shape.F₂, firstVec, vmap_blocks, vmap_zero, vmap_single]

private theorem vmap_labelVec {a b c d : ℕ} (l : Vec b R) :
    vmap f (labelVec l : Vec (a + b + c + d) R) = labelVec (vmap f l) := by
  simp only [labelVec, vmap_blocks, vmap_zero]

/-- The construction commutes with ring homomorphisms. Let `f : R → S` be a ring homomorphism.
Then the tensor of side `s` built over `S` from the images of the parameters and of the placement
is the image under `f` of the tensor of side `s` built over `R`. -/
theorem tensor_map (s : Fin 2) : (P.map f).tensor (L.map f) s = tmap f (P.tensor L s) := by
  have hc : tmap f (P.core s) = (P.map f).core s := by
    simp only [core, tmap_sum, tmap_pure, vmap_base₀, vmap_base₁, vmap_base₂]
    rfl
  have h₀ : tmap f (P.slices₀ L s) = (P.map f).slices₀ (L.map f) s := by
    simp only [slices₀, tmap_cycle, tmap_swap, tmap_localTerms, vmap_labelVec, vmap_labelB,
      vmap_labelD, vmap_F₀, vmap_mulVec, vmap_neg, vmap_single]
    rw [funext fun g => funext fun c => vmap_leftD f S.base₂ S.base₂ (vmap_base₂ f) _ _ _ _ _ g c]
    simp only [localQ_map, vmap_F₀, ← map_W₀]
    rfl
  have h₁ : tmap f (P.slices₁ L s) = (P.map f).slices₁ (L.map f) s := by
    simp only [slices₁, tmap_cycle, tmap_localTerms, vmap_labelVec, vmap_labelB,
      vmap_labelD, vmap_F₁, vmap_mulVec, vmap_neg, vmap_single]
    rw [funext fun g => funext fun c => vmap_leftD f S.base₂ S.base₂ (vmap_base₂ f) _ _ _ _ _ g c]
    simp only [localQ_map, vmap_F₁, ← map_W₁]
    rfl
  have h₂ : tmap f (P.slices₂ L s) = (P.map f).slices₂ (L.map f) s := by
    simp only [slices₂, tmap_cycle, tmap_localTerms, vmap_labelVec, vmap_labelB,
      vmap_labelD, vmap_F₂, vmap_mulVec, vmap_neg, vmap_single]
    rw [funext fun g => funext fun c => vmap_leftD f S.base₀ S.base₀ (vmap_base₀ f) _ _ _ _ _ g c]
    simp only [localQ_map, vmap_F₂, ← map_W₂]
    rfl
  simp only [tensor, tmap_add, tmap_smul, hc, h₀, h₁, h₂]
  rfl

end Params

/-! ## The integral placement -/

theorem headQ_map (n : ℕ) : (headQ n : Matrix (Fin n) (Fin n) R).map f = headQ n := by
  ext c d
  simp [headQ, Matrix.vandermonde_apply]

/-- A ring homomorphism fixes the last rows `Q_tail` of `Q`. -/
theorem tailQ_map (n r : ℕ) : (tailQ n r : Matrix (Fin r) (Fin n) R).map f = tailQ n r := by
  ext c d
  simp [tailQ]

/-- A ring homomorphism sends the determinant of `Q₀` over `R` to the determinant of `Q₀` over
`S`. -/
theorem headQ_det_map (n : ℕ) :
    f (headQ n : Matrix (Fin n) (Fin n) R).det = (headQ n : Matrix (Fin n) (Fin n) S').det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, headQ_map]

/-- A ring homomorphism sends the adjugate of `Q₀` over `R` to the adjugate of `Q₀` over `S`. -/
theorem headQ_adjugate_map (n : ℕ) :
    (headQ n : Matrix (Fin n) (Fin n) R).adjugate.map f = (headQ n).adjugate := by
  have h := RingHom.map_adjugate f (headQ n : Matrix (Fin n) (Fin n) R)
  rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, headQ_map] at h
  exact h

/-- The integral coordinate change commutes with ring homomorphisms, provided its two placing maps
do. -/
theorem vmap_adjChange {n r e : ℕ} (base : Vec n R →ₗ[R] Vec e R) (slot : Vec r R →ₗ[R] Vec e R)
    (base' : Vec n S' →ₗ[S'] Vec e S') (slot' : Vec r S' →ₗ[S'] Vec e S')
    (hb : ∀ x, vmap f (base x) = base' (vmap f x)) (hs : ∀ x, vmap f (slot x) = slot' (vmap f x))
    (v : Vec (n + r) R) : vmap f (adjChange base slot v) = adjChange base' slot' (vmap f v) := by
  simp only [adjChange, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, Matrix.mulVecLin_apply, vmap_add, hb, hs,
    vmap_sub, vmap_smul, vmap_mulVec, headQ_det_map, headQ_adjugate_map, tailQ_map]
  rfl

private theorem toMatrix'_map {u e : ℕ} (φ : Vec u R →ₗ[R] Vec e R) (φ' : Vec u S' →ₗ[S'] Vec e S')
    (h : ∀ v, vmap f (φ v) = φ' (vmap f v)) :
    (LinearMap.toMatrix' φ).map f = LinearMap.toMatrix' φ' := by
  ext i c
  rw [Matrix.map_apply, LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply, ← vmap_single f c,
    ← h]
  rfl

private theorem vmap_appendLeft {a b : ℕ} (x : Vec a R) :
    vmap f (appendLeft x : Vec (a + b) R) = appendLeft (vmap f x) := by
  change vmap f (Fin.append x 0) = Fin.append (vmap f x) 0
  rw [vmap_append, vmap_zero]

private theorem vmap_appendRight {a b : ℕ} (x : Vec b R) :
    vmap f (appendRight x : Vec (a + b) R) = appendRight (vmap f x) := by
  change vmap f (Fin.append 0 x) = Fin.append 0 (vmap f x)
  rw [vmap_append, vmap_zero]

/-- A ring homomorphism sends the integral placement of a shape over `R` to the integral
placement of the same shape over `S`. -/
theorem Shape.adjPlacement_map (S : Shape) : (S.adjPlacement R).map f = S.adjPlacement S' := by
  simp only [Placement.map, Shape.adjPlacement, map_mul, headQ_det_map]
  congr 1
  · refine toMatrix'_map f _ _ fun v => ?_
    simp only [LinearMap.smul_apply, vmap_smul, headQ_det_map]
    rw [vmap_adjChange f _ _ (appendLeft.comp (appendLeft.comp appendLeft))
      (appendRight.comp appendLeft)
      (fun x => by simp only [LinearMap.comp_apply, vmap_appendLeft])
      (fun x => by simp only [LinearMap.comp_apply, vmap_appendLeft, vmap_appendRight])]
  · refine toMatrix'_map f _ _ fun v => ?_
    simp only [LinearMap.smul_apply, vmap_smul, headQ_det_map]
    rw [vmap_adjChange f _ _ (appendLeft.comp (appendLeft.comp appendLeft)) appendRight
      (fun x => by simp only [LinearMap.comp_apply, vmap_appendLeft])
      (fun x => by simp only [vmap_appendRight])]
  · refine toMatrix'_map f _ _ fun v => ?_
    simp only [LinearMap.smul_apply, vmap_smul, headQ_det_map]
    rw [vmap_adjChange f _ _ (appendLeft.comp (appendLeft.comp appendLeft))
      (appendRight.comp appendRight)
      (fun x => by simp only [LinearMap.comp_apply, vmap_appendLeft])
      (fun x => by simp only [LinearMap.comp_apply, vmap_appendRight])]

/-! ## The integer tensors over other rings -/

/-- The parameters of the explicit pair cast to a commutative ring `K`. -/
abbrev explicitParamsIn (K : Type*) [CommRing K] : Params explicitShape K :=
  explicitParams.map (Int.castRingHom K)

/-- The integer tensors over another ring. Let `K` be a commutative ring. The cast to `K` of the
integer tensor of side `s` is `12!² · D_*` times the tensor of side `s` built over `K` from the
cast parameters with the integral placement over `K`, where `D_* = ∏_{j ≤ 12} j!`. -/
theorem explicitTensor_cast (K : Type*) [CommRing K] (s : Fin 2) :
    (fun i j o => ((explicitTensor s i j o : ℤ) : K)) =
      ((Nat.factorial 12 ^ 2 * Explicit.normalizer : ℕ) : K) •
        (explicitParamsIn K).tensor (explicitPlacement K) s := by
  have h := (explicitParams.tensor_map (Int.castRingHom K) (explicitPlacement ℤ) s).symm
  rw [Shape.adjPlacement_map] at h
  change tmap (Int.castRingHom K) (((Nat.factorial 12 ^ 2 * Explicit.normalizer : ℕ) : ℤ) •
    explicitParams.tensor (explicitPlacement ℤ) s) = _
  rw [tmap_smul, h]
  simp

end OpenTanuki.Additivity.ExplicitPair
