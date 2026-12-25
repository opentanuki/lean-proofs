import OpenTanuki.Additivity.ExplicitPair.RecoveryLemmas
import OpenTanuki.Additivity.ExplicitPair.Assertions
import Mathlib.Algebra.CharZero.Infinite

/-!
# The explicit pair: recovering a modified core from a residual tensor

Fix a shape, a side `s` and the rational placement. A residual tensor `T` of side `s` lies in
`A₀ ⊗ A₁ ⊗ A₂`, where `A_i` consists of the base of mode `i` and the auxiliary spaces placed in
mode `i`. This module proves that `T` maps to a modified core of side `s` by linear maps on its
three modes, provided the matrix `M` of each attachment has the column agreement property at the
rank of `T` (`Params.residualRecovery_of_columnAgreement`).

Attachment `i` has slice mode `i`, first matrix mode `j` and right matrix mode `k`. Its first
auxiliary space `F_i` lies in mode `j`. Its local right space `K^u` stands for the base of mode `k`
together with its right auxiliary space `U_i`, and `Q` is the `u × n` matrix with
`Q c d = (c + 1)^d` that represents the inclusion of the base, where `n` is the width of the base
of mode `k`. The argument has two steps.

1. Agreeing columns. Contract `T` in mode `i` by a functional `ψ`, project mode `j` onto `F_i` and
   take local coordinates in mode `k`. The projection onto `F_i` kills the core. It also kills
   the attachment with slice mode `k`, whose factors in mode `j` lie in the base of mode `j` and
   in an auxiliary space of its own. Attachment `i` contributes the leakage matrix
   `E_bc = M_bc ((V r_c)_b - l_b)`, where `l_b` and `(r_c)_g` are the values of `ψ` on the slice
   vectors of the matrices `B_b` and `D_gc`. The remaining attachment has slice mode `j`, and its
   factors in mode `k` lie in the base of mode `k` and in an auxiliary space of its own. Local
   coordinates kill the latter, so its rows lie in the row space of `Qᵀ`
   (`Params.contractProj₀_residual` and its two companions). Hence `E` has rank at most
   `rank T` modulo the row space of `Qᵀ`. The column agreement property then gives a set of `n`
   columns on which the vectors `r_c` agree. One set serves every `ψ`, so the slice vectors of
   the matrices `D_gc` themselves agree on a set `J` of `n` columns
   (`Params.exists_common_columns₀` and its two companions).
2. Retraction. Choose a left inverse `R` of `Q` supported on `J`. The maps on the three modes
   kill the first auxiliary spaces and send each local right space through `R`. Since `R Q = 1`,
   they fix the bases. They kill the matrices `B_b` and send `D_gc` to `R e_c ⊗ W_g Q_c`. On `J`
   the slice vectors of `D_gc` equal a common vector `ζ_g`, and `∑ c, R e_c ⊗ W_g Q_c = W_g`.
   So the image of `T` is the modified core whose map `L_i` sends `e_g` to the image of `ζ_g`.

The row space of `Qᵀ` depends neither on the core nor on the other attachments. So the three sets
`J` all come from `T` itself, the attachments may be treated in any order, and one triple of maps
handles all three at once. The rank bound `ρ` that the column agreement property needs is the
rank of `T`, and no field beyond `K` is used.
-/

namespace OpenTanuki.Additivity.ExplicitPair

open Finset Matrix

/-! ## Sums of slices -/

section SliceSums

variable {R : Type*} [CommRing R] {s a b c : ℕ}

/-- The tensor `∑ ν, z ν ⊗ M ν`, with the vectors `z ν` in the first mode and the slices `M ν` in
the other two. -/
def sliceFirst (z : Fin s → Vec a R) (M : Tensor s b c R) : Tensor a b c R :=
  fun i j o => ∑ ν, z ν i * M ν j o

/-- The tensor `∑ ν, M ν ⊗₁ z ν`, with the vectors `z ν` in the second mode. -/
def sliceSecond (z : Fin s → Vec b R) (M : Tensor s a c R) : Tensor a b c R :=
  fun i j o => ∑ ν, z ν j * M ν i o

/-- The tensor `∑ ν, M ν ⊗ z ν`, with the vectors `z ν` in the third mode. -/
def sliceThird (z : Fin s → Vec c R) (M : Tensor s a b R) : Tensor a b c R :=
  fun i j o => ∑ ν, z ν o * M ν i j

/-- A base tensor with added slice terms is the base plus the three sums of slices. -/
theorem addSliceTerms_eq_add {a₀ a₁ a₂ s₀ s₁ s₂ : ℕ} (T : Tensor a₀ a₁ a₂ R)
    (M₀ : Tensor s₀ a₁ a₂ R) (M₁ : Tensor s₁ a₀ a₂ R) (M₂ : Tensor s₂ a₀ a₁ R)
    (z₀ : Fin s₀ → Vec a₀ R) (z₁ : Fin s₁ → Vec a₁ R) (z₂ : Fin s₂ → Vec a₂ R) :
    T.addSliceTerms M₀ M₁ M₂ z₀ z₁ z₂ =
      T + sliceFirst z₀ M₀ + sliceSecond z₁ M₁ + sliceThird z₂ M₂ := rfl

/-- `sliceFirst` is additive in the slices. -/
theorem sliceFirst_add (z : Fin s → Vec a R) (M M' : Tensor s b c R) :
    sliceFirst z (M + M') = sliceFirst z M + sliceFirst z M' := by
  funext i j o; simp [sliceFirst, mul_add, Finset.sum_add_distrib]

/-- `sliceSecond` is additive in the slices. -/
theorem sliceSecond_add (z : Fin s → Vec b R) (M M' : Tensor s a c R) :
    sliceSecond z (M + M') = sliceSecond z M + sliceSecond z M' := by
  funext i j o; simp [sliceSecond, mul_add, Finset.sum_add_distrib]

/-- `sliceThird` is additive in the slices. -/
theorem sliceThird_add (z : Fin s → Vec c R) (M M' : Tensor s a b R) :
    sliceThird z (M + M') = sliceThird z M + sliceThird z M' := by
  funext i j o; simp [sliceThird, mul_add, Finset.sum_add_distrib]

/-- `sliceFirst` commutes with finite sums of slices. -/
theorem sliceFirst_sum {ι : Type*} (A : Finset ι) (z : Fin s → Vec a R)
    (M : ι → Tensor s b c R) : sliceFirst z (∑ x ∈ A, M x) = ∑ x ∈ A, sliceFirst z (M x) := by
  funext i j o; simp only [sliceFirst, Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]

/-- `sliceSecond` commutes with finite sums of slices. -/
theorem sliceSecond_sum {ι : Type*} (A : Finset ι) (z : Fin s → Vec b R)
    (M : ι → Tensor s a c R) : sliceSecond z (∑ x ∈ A, M x) = ∑ x ∈ A, sliceSecond z (M x) := by
  funext i j o; simp only [sliceSecond, Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]

/-- `sliceThird` commutes with finite sums of slices. -/
theorem sliceThird_sum {ι : Type*} (A : Finset ι) (z : Fin s → Vec c R)
    (M : ι → Tensor s a b R) : sliceThird z (∑ x ∈ A, M x) = ∑ x ∈ A, sliceThird z (M x) := by
  funext i j o; simp only [sliceThird, Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]

/-- The slices of a pure tensor `l ⊗ y ⊗ w`, multiplied in the first mode by the vectors `z ν`,
sum to `(∑ ν, l ν z ν) ⊗ y ⊗ w`. -/
theorem sliceFirst_pure (z : Fin s → Vec a R) (l : Vec s R) (y : Vec b R) (w : Vec c R) :
    sliceFirst z (Tensor.pure l y w) = Tensor.pure (∑ ν, l ν • z ν) y w := by
  funext i j o
  simp only [sliceFirst, Tensor.pure, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The slices of a pure tensor `l ⊗ x ⊗ w`, multiplied in the second mode by the vectors `z ν`,
sum to `x ⊗ (∑ ν, l ν z ν) ⊗ w`. -/
theorem sliceSecond_pure (z : Fin s → Vec b R) (l : Vec s R) (x : Vec a R) (w : Vec c R) :
    sliceSecond z (Tensor.pure l x w) = Tensor.pure x (∑ ν, l ν • z ν) w := by
  funext i j o
  simp only [sliceSecond, Tensor.pure, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The slices of a pure tensor `l ⊗ x ⊗ y`, multiplied in the third mode by the vectors `z ν`,
sum to `x ⊗ y ⊗ (∑ ν, l ν z ν)`. -/
theorem sliceThird_pure (z : Fin s → Vec c R) (l : Vec s R) (x : Vec a R) (y : Vec b R) :
    sliceThird z (Tensor.pure l x y) = Tensor.pure x y (∑ ν, l ν • z ν) := by
  funext i j o
  simp only [sliceThird, Tensor.pure, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Linear maps on the three modes are additive in the tensor. -/
theorem tensor_transform_add {m n k m' n' k' : ℕ} (T T' : Tensor m n k R)
    (P : Matrix (Fin m') (Fin m) R) (Q : Matrix (Fin n') (Fin n) R)
    (S : Matrix (Fin k') (Fin k) R) :
    (T + T').transform P Q S = T.transform P Q S + T'.transform P Q S := by
  funext i j o
  simp only [Tensor.transform_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- A pure tensor with a zero first factor is zero. -/
@[simp] theorem pure_zero_first {m n k : ℕ} (y : Vec n R) (w : Vec k R) :
    Tensor.pure (0 : Vec m R) y w = 0 := by
  funext i j o; simp [Tensor.pure]

/-- A pure tensor with a zero third factor is zero. -/
@[simp] theorem pure_zero_third {m n k : ℕ} (x : Vec m R) (y : Vec n R) :
    Tensor.pure x y (0 : Vec k R) = 0 := by
  funext i j o; simp [Tensor.pure]

end SliceSums

/-! ## Slice vectors of the attachment matrices -/

section Labels

variable {R : Type*} [CommRing R] {t p u a : ℕ}

/-- The slice vector of the matrix `B_b` among the vectors `z`, indexed by the `t + p u` labels of
an attachment. -/
def labelVecB (z : Fin (t + p * u) → Vec a R) (b : Fin t) : Vec a R := z (Fin.castAdd (p * u) b)

/-- The slice vector of the matrix `D_gc` among the vectors `z`. -/
def labelVecD (z : Fin (t + p * u) → Vec a R) (g : Fin p) (c : Fin u) : Vec a R :=
  z (Fin.natAdd t (finProdFinEquiv (g, c)))

/-- Combining the vectors `z` with the coordinates of the label of `B_b` picks its slice
vector. -/
theorem sum_labelB_smul (z : Fin (t + p * u) → Vec a R) (b : Fin t) :
    ∑ ν, (labelB b : Vec (t + p * u) R) ν • z ν = labelVecB z b := by
  rw [Fin.sum_univ_add]
  simp [labelB, labelVecB, Pi.single_apply]

/-- Combining the vectors `z` with the coordinates of the label of `D_gc` picks its slice
vector. -/
theorem sum_labelD_smul (z : Fin (t + p * u) → Vec a R) (g : Fin p) (c : Fin u) :
    ∑ ν, (labelD g c : Vec (t + p * u) R) ν • z ν = labelVecD z g c := by
  rw [Fin.sum_univ_add]
  simp [labelD, labelVecD, Pi.single_apply]

end Labels

/-! ## The residual tensor as a sum of pure tensors -/

namespace Shape

variable (S : Shape) {R : Type*} [CommRing R]

/-- The factor `f_b` of the matrix `B_b` of attachment 0, in `A₂`. -/
def leftB₀ (b : Fin (S.t 0)) : Vec S.a₂ R := S.toA₂ (S.F₀ b)

/-- The factor `f_b` of the matrix `B_b` of attachment 1, in `A₂`. -/
def leftB₁ (b : Fin (S.t 1)) : Vec S.a₂ R := S.toA₂ (S.F₁ b)

/-- The factor `f_b` of the matrix `B_b` of attachment 2, in `A₀`. -/
def leftB₂ (b : Fin (S.t 2)) : Vec S.a₀ R := S.toA₀ (S.F₂ b)

end Shape

namespace Placement

variable {S : Shape} {R : Type*} [CommRing R] (L : Placement S R)

/-- The right factor `Φ e_c` of the matrix `D_gc` of attachment 0, in `A₁`. -/
def rightD₀ (c : Fin S.u₀) : Vec S.a₁ R := S.toA₁ (L.Φ₀ *ᵥ Pi.single c 1)

/-- The right factor `Φ e_c` of the matrix `D_gc` of attachment 1, in `A₀`. -/
def rightD₁ (c : Fin S.u₁) : Vec S.a₀ R := S.toA₀ (L.Φ₁ *ᵥ Pi.single c 1)

/-- The right factor `Φ e_c` of the matrix `D_gc` of attachment 2, in `A₁`. -/
def rightD₂ (c : Fin S.u₂) : Vec S.a₁ R := S.toA₁ (L.Φ₂ *ᵥ Pi.single c 1)

end Placement

namespace Params

section Factors

variable {S : Shape} {R : Type*} [CommRing R] (P : Params S R) (L : Placement S R)

/-- The right factor `-Φ M_b` of the matrix `B_b` of attachment 0, in `A₁`. -/
def rightB₀ (b : Fin (S.t 0)) : Vec S.a₁ R := S.toA₁ (L.Φ₀ *ᵥ -P.M₀ b)

/-- The first factor `W_g Qᵀ e_c + ∑ b, V_bg M_bc f_b` of the matrix `D_gc` of attachment 0, in
`A₂`. -/
def leftD₀ (s : Fin 2) (g : Fin (S.n 0)) (c : Fin S.u₀) : Vec S.a₂ R :=
  S.toA₂ (leftD S.base₂ (P.W₀ s) (localQ S.u₀ (S.n 1)) (P.V 0) P.M₀ S.F₀ g c)

/-- The right factor `-Φ M_b` of the matrix `B_b` of attachment 1, in `A₀`. -/
def rightB₁ (b : Fin (S.t 1)) : Vec S.a₀ R := S.toA₀ (L.Φ₁ *ᵥ -P.M₁ b)

/-- The first factor of the matrix `D_gc` of attachment 1, in `A₂`. -/
def leftD₁ (s : Fin 2) (g : Fin (S.n 1)) (c : Fin S.u₁) : Vec S.a₂ R :=
  S.toA₂ (leftD S.base₂ (P.W₁ s) (localQ S.u₁ (S.n 0)) (P.V 1) P.M₁ S.F₁ g c)

/-- The first factor of the matrix `D_gc` of attachment 2, in `A₀`. -/
def leftD₂ (s : Fin 2) (g : Fin (S.n 2)) (c : Fin S.u₂) : Vec S.a₀ R :=
  S.toA₀ (leftD S.base₀ (P.W₂ s) (localQ S.u₂ (S.n 1)) (P.V 2) P.M₂ S.F₂ g c)

/-- The right factor `-Φ M_b` of the matrix `B_b` of attachment 2, in `A₁`. -/
def rightB₂ (b : Fin (S.t 2)) : Vec S.a₁ R := S.toA₁ (L.Φ₂ *ᵥ -P.M₂ b)

end Factors

variable {S : Shape} {K : Type*} [Field K] (P : Params S K) (L : Placement S K)

/-- The residual tensor as a sum of pure tensors. It is the core plus, for each attachment, the
terms `z ⊗ B_b` and `z ⊗ D_gc` with the slice vector `z` of each matrix in the slice mode of the
attachment. -/
theorem residual_eq (s : Fin 2) (z₀ : Fin S.labels₀ → Vec S.a₀ K)
    (z₁ : Fin S.labels₁ → Vec S.a₁ K) (z₂ : Fin S.labels₂ → Vec S.a₂ K) :
    P.residual L s z₀ z₁ z₂ = P.baseCore s +
      (∑ b, Tensor.pure (labelVecB z₀ b) (P.rightB₀ L b) (S.leftB₀ b) +
        ∑ g, ∑ c, Tensor.pure (labelVecD z₀ g c) (L.rightD₀ c) (P.leftD₀ s g c)) +
      (∑ b, Tensor.pure (P.rightB₁ L b) (labelVecB z₁ b) (S.leftB₁ b) +
        ∑ g, ∑ c, Tensor.pure (L.rightD₁ c) (labelVecD z₁ g c) (P.leftD₁ s g c)) +
      (∑ b, Tensor.pure (S.leftB₂ b) (P.rightB₂ L b) (labelVecB z₂ b) +
        ∑ g, ∑ c, Tensor.pure (P.leftD₂ s g c) (L.rightD₂ c) (labelVecD z₂ g c)) := by
  rw [residual, addSliceTerms_eq_add, attach₀, attach₁, attach₂]
  simp only [localTerms, Tensor.swap_add, Tensor.cycle_add, Tensor.swap_sum, Tensor.cycle_sum,
    Tensor.swap_pure, Tensor.cycle_pure, sliceFirst_add, sliceFirst_sum, sliceFirst_pure,
    sliceSecond_add, sliceSecond_sum, sliceSecond_pure, sliceThird_add, sliceThird_sum,
    sliceThird_pure, sum_labelB_smul, sum_labelD_smul]
  rfl

end Params

/-! ## Blocks of the spaces `A_i` and local coordinates -/

section BlockMaps

variable {K : Type*} [Field K] {a c d : ℕ}

/-- The base block `x` of a vector `(x, f, v)` with blocks of sizes `a`, `c` and `d`. -/
def baseOf : Vec (a + c + d) K →ₗ[K] Vec a K :=
  LinearMap.funLeft K K (Fin.castAdd d ∘ Fin.castAdd c)

/-- The first auxiliary block `f` of a vector `(x, f, v)`. -/
def firstOf : Vec (a + c + d) K →ₗ[K] Vec c K :=
  LinearMap.funLeft K K (Fin.castAdd d ∘ Fin.natAdd a)

/-- The right auxiliary block `v` of a vector `(x, f, v)`. -/
def rightOf : Vec (a + c + d) K →ₗ[K] Vec d K := LinearMap.funLeft K K (Fin.natAdd (a + c))

@[simp] theorem baseOf_append (x : Vec a K) (f : Vec c K) (v : Vec d K) :
    baseOf (Fin.append (Fin.append x f) v) = x := by
  funext i; simp [baseOf, LinearMap.funLeft_apply]

@[simp] theorem firstOf_append (x : Vec a K) (f : Vec c K) (v : Vec d K) :
    firstOf (Fin.append (Fin.append x f) v) = f := by
  funext i; simp [firstOf, LinearMap.funLeft_apply]

@[simp] theorem rightOf_append (x : Vec a K) (f : Vec c K) (v : Vec d K) :
    rightOf (Fin.append (Fin.append x f) v) = v := by
  funext i; simp [rightOf, LinearMap.funLeft_apply]

/-- The first block of a concatenation. -/
@[simp] theorem funLeft_castAdd_append {m n : ℕ} (x : Vec m K) (y : Vec n K) :
    LinearMap.funLeft K K (Fin.castAdd n) (Fin.append x y) = x := by
  funext i; simp [LinearMap.funLeft_apply]

/-- The second block of a concatenation. -/
@[simp] theorem funLeft_natAdd_append {m n : ℕ} (x : Vec m K) (y : Vec n K) :
    LinearMap.funLeft K K (Fin.natAdd m) (Fin.append x y) = y := by
  funext i; simp [LinearMap.funLeft_apply]

/-- The map `appendRight` puts a vector after a zero block. -/
theorem appendRight_eq_append {m n : ℕ} (y : Vec n K) :
    (appendRight y : Vec (m + n) K) = Fin.append 0 y := rfl

end BlockMaps

section LocalCoordinates

variable {K : Type*} [Field K]

/-- The first `n` rows of `Q` form the Vandermonde matrix `Q₀`. -/
theorem localQ_castAdd {n r : ℕ} (h : Vec n K) (d : Fin n) :
    ((localQ (n + r) n : Matrix (Fin (n + r)) (Fin n) K) *ᵥ h) (Fin.castAdd r d) =
      ((headQ n : Matrix (Fin n) (Fin n) K) *ᵥ h) d := by
  simp [Matrix.mulVec, dotProduct, localQ, headQ, Matrix.vandermonde_apply]

/-- The last `r` rows of `Q` form the matrix `Q_tail`. -/
theorem localQ_natAdd {n r : ℕ} (h : Vec n K) (e : Fin r) :
    ((localQ (n + r) n : Matrix (Fin (n + r)) (Fin n) K) *ᵥ h) (Fin.natAdd n e) =
      ((tailQ n r : Matrix (Fin r) (Fin n) K) *ᵥ h) e := by
  simp [Matrix.mulVec, dotProduct, localQ, tailQ]

/-- The base coordinates `Q₀⁻¹ v_head` of a local vector `v ∈ K^(n + r)`. -/
noncomputable def headCoord {n r : ℕ} (v : Vec (n + r) K) : Vec n K :=
  (headQ n : Matrix (Fin n) (Fin n) K)⁻¹ *ᵥ (v ∘ Fin.castAdd r)

/-- The auxiliary coordinates `v_tail - Q_tail Q₀⁻¹ v_head` of a local vector `v ∈ K^(n + r)`. -/
noncomputable def tailCoord {n r : ℕ} (v : Vec (n + r) K) : Vec r K :=
  v ∘ Fin.natAdd n - (tailQ n r : Matrix (Fin r) (Fin n) K) *ᵥ headCoord v

/-- A local vector is recovered from its coordinates: over a field of characteristic zero,
`Q (Q₀⁻¹ v_head) + (0, v_tail - Q_tail Q₀⁻¹ v_head) = v`. -/
theorem localQ_headCoord_add [CharZero K] {n r : ℕ} (v : Vec (n + r) K) :
    (localQ (n + r) n : Matrix (Fin (n + r)) (Fin n) K) *ᵥ headCoord v +
      Fin.append (0 : Vec n K) (tailCoord v) = v := by
  funext i
  induction i using Fin.addCases with
  | left d =>
    rw [Pi.add_apply, localQ_castAdd, Fin.append_left, Pi.zero_apply, add_zero, headCoord,
      Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (headQ_det_ne_zero n)), Matrix.one_mulVec]
    rfl
  | right e =>
    rw [Pi.add_apply, localQ_natAdd, Fin.append_right, tailCoord]
    simp

end LocalCoordinates

/-! ## The factors in the blocks of `A_i` -/

section NormalForms

variable {S : Shape} {K : Type*} [Field K]

/-- A base vector of mode 0 in the blocks of `A₀`. -/
theorem toA₀_base₀ (x : Vec (S.n 0) K) : S.toA₀ (S.base₀ x) = Fin.append (Fin.append x 0) 0 :=
  restrictA_baseVec x

/-- A base vector of mode 1 in the blocks of `A₁`. -/
theorem toA₁_base₁ (x : Vec (S.n 1) K) : S.toA₁ (S.base₁ x) = Fin.append (Fin.append x 0) 0 :=
  restrictA_baseVec x

/-- A base vector of mode 2 in the blocks of `A₂`. -/
theorem toA₂_base₂ (x : Vec (S.n 2) K) : S.toA₂ (S.base₂ x) = Fin.append (Fin.append x 0) 0 :=
  restrictA_baseVec x

/-- The factor `f_b` of attachment 0 lies in the block `F₀` of `A₂`. -/
theorem leftB₀_eq (b : Fin (S.t 0)) :
    (S.leftB₀ b : Vec S.a₂ K) = Fin.append (Fin.append 0 (Fin.append (Pi.single b 1) 0)) 0 :=
  restrictA_firstVec _

/-- The factor `f_b` of attachment 1 lies in the block `F₁` of `A₂`. -/
theorem leftB₁_eq (b : Fin (S.t 1)) :
    (S.leftB₁ b : Vec S.a₂ K) = Fin.append (Fin.append 0 (Fin.append 0 (Pi.single b 1))) 0 :=
  restrictA_firstVec _

/-- The factor `f_b` of attachment 2 lies in the block `F₂` of `A₀`. -/
theorem leftB₂_eq (b : Fin (S.t 2)) :
    (S.leftB₂ b : Vec S.a₀ K) = Fin.append (Fin.append 0 (Pi.single b 1)) 0 :=
  restrictA_firstVec _

private theorem restrictA_append_zero {a b c d : ℕ} (w : Vec d K) :
    restrictA (Fin.append (0 : Vec (a + b + c) K) w) = Fin.append (0 : Vec (a + c) K) w := by
  have h : (Fin.append (0 : Vec (a + b + c) K) w) = blocks 0 0 0 w := by
    simp only [blocks, append_zero_zero]
  rw [h, restrictA_blocks, append_zero_zero]

/-- The rational placement of attachment 0 in the blocks of `A₁`: a local vector `v` goes to its
base coordinates and its coordinates in `U₀`. -/
theorem toA₁_Φ₀ (v : Vec S.u₀ K) :
    S.toA₁ ((S.invPlacement K).Φ₀ *ᵥ v) =
      Fin.append (Fin.append (headCoord v) 0) (Fin.append (tailCoord v) 0) := by
  have h : (S.invPlacement K).Φ₀ *ᵥ v = (baseVec (headCoord v) : Vec S.dim₁ K) +
      Fin.append (0 : Vec (S.n 1 + S.labels₁ + 0) K) (Fin.append (tailCoord v) 0) := by
    simp only [Shape.invPlacement, LinearMap.toMatrix'_mulVec, invChange, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.sub_apply, Matrix.mulVecLin_apply]
    rfl
  rw [h, map_add, Shape.toA₁, restrictA_baseVec, restrictA_append_zero, append_add_append]
  simp

/-- The rational placement of attachment 1 in the blocks of `A₀`. -/
theorem toA₀_Φ₁ (v : Vec S.u₁ K) :
    S.toA₀ ((S.invPlacement K).Φ₁ *ᵥ v) =
      Fin.append (Fin.append (headCoord v) 0) (tailCoord v) := by
  have h : (S.invPlacement K).Φ₁ *ᵥ v = (baseVec (headCoord v) : Vec S.dim₀ K) +
      Fin.append (0 : Vec (S.n 0 + S.labels₀ + S.t 2) K) (tailCoord v) := by
    simp only [Shape.invPlacement, LinearMap.toMatrix'_mulVec, invChange, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.sub_apply, Matrix.mulVecLin_apply]
    rfl
  rw [h, map_add, Shape.toA₀, restrictA_baseVec, restrictA_append_zero, append_add_append]
  simp

/-- The rational placement of attachment 2 in the blocks of `A₁`. -/
theorem toA₁_Φ₂ (v : Vec S.u₂ K) :
    S.toA₁ ((S.invPlacement K).Φ₂ *ᵥ v) =
      Fin.append (Fin.append (headCoord v) 0) (Fin.append 0 (tailCoord v)) := by
  have h : (S.invPlacement K).Φ₂ *ᵥ v = (baseVec (headCoord v) : Vec S.dim₁ K) +
      Fin.append (0 : Vec (S.n 1 + S.labels₁ + 0) K) (Fin.append 0 (tailCoord v)) := by
    simp only [Shape.invPlacement, LinearMap.toMatrix'_mulVec, invChange, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.sub_apply, Matrix.mulVecLin_apply]
    rfl
  rw [h, map_add, Shape.toA₁, restrictA_baseVec, restrictA_append_zero, append_add_append]
  simp

variable (P : Params S K)

/-- The first factor of `D_gc` of attachment 0 in the blocks of `A₂`: the base part `W_g Q_c` and
the part `(V_bg M_bc)_b` in `F₀`. -/
theorem leftD₀_eq (s : Fin 2) (g : Fin (S.n 0)) (c : Fin S.u₀) :
    P.leftD₀ s g c = Fin.append (Fin.append (P.W₀ s g *ᵥ localQ S.u₀ (S.n 1) c)
      (Fin.append (fun b => P.V 0 b g * P.M₀ b c) 0)) 0 := by
  rw [Params.leftD₀, leftD, map_add, map_sum, toA₂_base₂]
  simp only [map_smul]
  change _ + ∑ b, _ • S.leftB₀ b = _
  simp only [leftB₀_eq, append_smul, smul_zero, sum_append, Finset.sum_const_zero,
    append_add_append, add_zero, zero_add, sum_smul_single]

/-- The first factor of `D_gc` of attachment 1 in the blocks of `A₂`. -/
theorem leftD₁_eq (s : Fin 2) (g : Fin (S.n 1)) (c : Fin S.u₁) :
    P.leftD₁ s g c = Fin.append (Fin.append (P.W₁ s g *ᵥ localQ S.u₁ (S.n 0) c)
      (Fin.append 0 (fun b => P.V 1 b g * P.M₁ b c))) 0 := by
  rw [Params.leftD₁, leftD, map_add, map_sum, toA₂_base₂]
  simp only [map_smul]
  change _ + ∑ b, _ • S.leftB₁ b = _
  simp only [leftB₁_eq, append_smul, smul_zero, sum_append, Finset.sum_const_zero,
    append_add_append, add_zero, zero_add, sum_smul_single]

/-- The first factor of `D_gc` of attachment 2 in the blocks of `A₀`. -/
theorem leftD₂_eq (s : Fin 2) (g : Fin (S.n 2)) (c : Fin S.u₂) :
    P.leftD₂ s g c = Fin.append (Fin.append (P.W₂ s g *ᵥ localQ S.u₂ (S.n 1) c)
      (fun b => P.V 2 b g * P.M₂ b c)) 0 := by
  rw [Params.leftD₂, leftD, map_add, map_sum, toA₀_base₀]
  simp only [map_smul]
  change _ + ∑ b, _ • S.leftB₂ b = _
  simp only [leftB₂_eq, append_smul, smul_zero, sum_append, Finset.sum_const_zero,
    append_add_append, add_zero, zero_add, sum_smul_single]

end NormalForms

/-! ## Projections, local coordinates and retractions -/

namespace Shape

variable (S : Shape) (K : Type*) [Field K]

/-- The coordinates of a vector of `A₂` in the first auxiliary space `F₀` of attachment 0. -/
def projF₀ : Vec S.a₂ K →ₗ[K] Vec (S.t 0) K :=
  LinearMap.funLeft K K (Fin.castAdd (S.t 1)) ∘ₗ firstOf

/-- The coordinates of a vector of `A₂` in the first auxiliary space `F₁` of attachment 1. -/
def projF₁ : Vec S.a₂ K →ₗ[K] Vec (S.t 1) K :=
  LinearMap.funLeft K K (Fin.natAdd (S.t 0)) ∘ₗ firstOf

/-- The coordinates of a vector of `A₀` in the first auxiliary space `F₂` of attachment 2. -/
def projF₂ : Vec S.a₀ K →ₗ[K] Vec (S.t 2) K := firstOf

/-- The local coordinates of attachment 0 on `A₁`: a vector with base part `x` and part `w` in
the right auxiliary space `U₀` goes to `Q x + (0, w)`. The part in `U₂` is dropped. -/
def localU₀ : Vec S.a₁ K →ₗ[K] Vec S.u₀ K :=
  (localQ S.u₀ (S.n 1) : Matrix (Fin S.u₀) (Fin (S.n 1)) K).mulVecLin ∘ₗ baseOf +
    appendRight ∘ₗ LinearMap.funLeft K K (Fin.castAdd (S.r 2)) ∘ₗ rightOf

/-- The local coordinates of attachment 1 on `A₀`: `x + w ↦ Q x + (0, w)` for a base part `x` and
a part `w` in `U₁`. The part in `F₂` is dropped. -/
def localU₁ : Vec S.a₀ K →ₗ[K] Vec S.u₁ K :=
  (localQ S.u₁ (S.n 0) : Matrix (Fin S.u₁) (Fin (S.n 0)) K).mulVecLin ∘ₗ baseOf +
    appendRight ∘ₗ rightOf

/-- The local coordinates of attachment 2 on `A₁`: `x + w ↦ Q x + (0, w)` for a base part `x` and
a part `w` in `U₂`. The part in `U₀` is dropped. -/
def localU₂ : Vec S.a₁ K →ₗ[K] Vec S.u₂ K :=
  (localQ S.u₂ (S.n 1) : Matrix (Fin S.u₂) (Fin (S.n 1)) K).mulVecLin ∘ₗ baseOf +
    appendRight ∘ₗ LinearMap.funLeft K K (Fin.natAdd (S.r 0)) ∘ₗ rightOf

variable {S K}

/-- The retraction of `A₀` onto the base of mode 0 through an `n₀ × u₁` matrix `R₁`: a vector with
base part `x` and part `w` in `U₁` goes to `x + R₁ (0, w)`. The part in `F₂` is dropped. When
`R₁ Q = 1`, this is `R₁` applied to the local coordinates of attachment 1. -/
def retract₀ (R₁ : Matrix (Fin (S.n 0)) (Fin S.u₁) K) : Vec S.a₀ K →ₗ[K] Vec (S.n 0) K :=
  baseOf + R₁.mulVecLin ∘ₗ appendRight ∘ₗ rightOf

/-- The retraction of `A₁` onto the base of mode 1 through matrices `R₀` and `R₂`: a vector with
base part `x` and parts `w₀ ∈ U₀`, `w₂ ∈ U₂` goes to `x + R₀ (0, w₀) + R₂ (0, w₂)`. -/
def retract₁ (R₀ : Matrix (Fin (S.n 1)) (Fin S.u₀) K) (R₂ : Matrix (Fin (S.n 1)) (Fin S.u₂) K) :
    Vec S.a₁ K →ₗ[K] Vec (S.n 1) K :=
  baseOf + R₀.mulVecLin ∘ₗ appendRight ∘ₗ LinearMap.funLeft K K (Fin.castAdd (S.r 2)) ∘ₗ rightOf +
    R₂.mulVecLin ∘ₗ appendRight ∘ₗ LinearMap.funLeft K K (Fin.natAdd (S.r 0)) ∘ₗ rightOf

variable (S K)

/-- The projection of `A₂` onto the base of mode 2, dropping `F₀` and `F₁`. -/
def retract₂ : Vec S.a₂ K →ₗ[K] Vec (S.n 2) K := baseOf

end Shape

section Values

variable {S : Shape} {K : Type*} [Field K] (P : Params S K)

@[simp] theorem projF₀_base (x : Vec (S.n 2) K) : S.projF₀ K (S.toA₂ (S.base₂ x)) = 0 := by
  rw [toA₂_base₂]; simp only [Shape.projF₀, LinearMap.comp_apply, firstOf_append, map_zero]

@[simp] theorem projF₀_leftB₀ (b : Fin (S.t 0)) : S.projF₀ K (S.leftB₀ b) = Pi.single b 1 := by
  rw [leftB₀_eq]
  simp only [Shape.projF₀, LinearMap.comp_apply, firstOf_append, funLeft_castAdd_append]

@[simp] theorem projF₀_leftD₀ (s : Fin 2) (g : Fin (S.n 0)) (c : Fin S.u₀) :
    S.projF₀ K (P.leftD₀ s g c) = fun b => P.V 0 b g * P.M₀ b c := by
  rw [leftD₀_eq]
  simp only [Shape.projF₀, LinearMap.comp_apply, firstOf_append, funLeft_castAdd_append]

@[simp] theorem projF₀_leftB₁ (b : Fin (S.t 1)) : S.projF₀ K (S.leftB₁ b) = 0 := by
  rw [leftB₁_eq]
  simp only [Shape.projF₀, LinearMap.comp_apply, firstOf_append, funLeft_castAdd_append]

@[simp] theorem projF₀_leftD₁ (s : Fin 2) (g : Fin (S.n 1)) (c : Fin S.u₁) :
    S.projF₀ K (P.leftD₁ s g c) = 0 := by
  rw [leftD₁_eq]
  simp only [Shape.projF₀, LinearMap.comp_apply, firstOf_append, funLeft_castAdd_append]

@[simp] theorem projF₁_base (x : Vec (S.n 2) K) : S.projF₁ K (S.toA₂ (S.base₂ x)) = 0 := by
  rw [toA₂_base₂]; simp only [Shape.projF₁, LinearMap.comp_apply, firstOf_append, map_zero]

@[simp] theorem projF₁_leftB₁ (b : Fin (S.t 1)) : S.projF₁ K (S.leftB₁ b) = Pi.single b 1 := by
  rw [leftB₁_eq]
  simp only [Shape.projF₁, LinearMap.comp_apply, firstOf_append, funLeft_natAdd_append]

@[simp] theorem projF₁_leftD₁ (s : Fin 2) (g : Fin (S.n 1)) (c : Fin S.u₁) :
    S.projF₁ K (P.leftD₁ s g c) = fun b => P.V 1 b g * P.M₁ b c := by
  rw [leftD₁_eq]
  simp only [Shape.projF₁, LinearMap.comp_apply, firstOf_append, funLeft_natAdd_append]

@[simp] theorem projF₁_leftB₀ (b : Fin (S.t 0)) : S.projF₁ K (S.leftB₀ b) = 0 := by
  rw [leftB₀_eq]
  simp only [Shape.projF₁, LinearMap.comp_apply, firstOf_append, funLeft_natAdd_append]

@[simp] theorem projF₁_leftD₀ (s : Fin 2) (g : Fin (S.n 0)) (c : Fin S.u₀) :
    S.projF₁ K (P.leftD₀ s g c) = 0 := by
  rw [leftD₀_eq]
  simp only [Shape.projF₁, LinearMap.comp_apply, firstOf_append, funLeft_natAdd_append]

@[simp] theorem projF₂_base (x : Vec (S.n 0) K) : S.projF₂ K (S.toA₀ (S.base₀ x)) = 0 := by
  rw [toA₀_base₀]; simp only [Shape.projF₂, firstOf_append]

@[simp] theorem projF₂_leftB₂ (b : Fin (S.t 2)) : S.projF₂ K (S.leftB₂ b) = Pi.single b 1 := by
  rw [leftB₂_eq]; simp only [Shape.projF₂, firstOf_append]

@[simp] theorem projF₂_leftD₂ (s : Fin 2) (g : Fin (S.n 2)) (c : Fin S.u₂) :
    S.projF₂ K (P.leftD₂ s g c) = fun b => P.V 2 b g * P.M₂ b c := by
  rw [leftD₂_eq]; simp only [Shape.projF₂, firstOf_append]

@[simp] theorem projF₂_Φ₁ (v : Vec S.u₁ K) :
    S.projF₂ K (S.toA₀ ((S.invPlacement K).Φ₁ *ᵥ v)) = 0 := by
  rw [toA₀_Φ₁]; simp only [Shape.projF₂, firstOf_append]

/-- The right factors of attachment 2 have local coordinates `Q x` for attachment 0: their part in
the right auxiliary space `U₂` is dropped. -/
@[simp] theorem localU₀_Φ₂ (v : Vec S.u₂ K) :
    S.localU₀ K (S.toA₁ ((S.invPlacement K).Φ₂ *ᵥ v)) =
      (localQ S.u₀ (S.n 1) : Matrix (Fin S.u₀) (Fin (S.n 1)) K) *ᵥ headCoord v := by
  rw [toA₁_Φ₂]
  simp only [Shape.localU₀, LinearMap.comp_apply, LinearMap.add_apply, baseOf_append,
    rightOf_append, funLeft_castAdd_append, map_zero, Matrix.mulVecLin_apply, add_zero]

/-- The right factors of attachment 0 have local coordinates `Q x` for attachment 2. -/
@[simp] theorem localU₂_Φ₀ (v : Vec S.u₀ K) :
    S.localU₂ K (S.toA₁ ((S.invPlacement K).Φ₀ *ᵥ v)) =
      (localQ S.u₂ (S.n 1) : Matrix (Fin S.u₂) (Fin (S.n 1)) K) *ᵥ headCoord v := by
  rw [toA₁_Φ₀]
  simp only [Shape.localU₂, LinearMap.comp_apply, LinearMap.add_apply, baseOf_append,
    rightOf_append, funLeft_natAdd_append, map_zero, Matrix.mulVecLin_apply, add_zero]

@[simp] theorem localU₁_leftB₂ (b : Fin (S.t 2)) : S.localU₁ K (S.leftB₂ b) = 0 := by
  rw [leftB₂_eq]
  simp only [Shape.localU₁, LinearMap.comp_apply, LinearMap.add_apply, baseOf_append,
    rightOf_append, map_zero, add_zero]

/-- The first factors of `D_gc` of attachment 2 have local coordinates `Q (W_g Q_c)` for
attachment 1: their part in `F₂` is dropped. -/
@[simp] theorem localU₁_leftD₂ (s : Fin 2) (g : Fin (S.n 2)) (c : Fin S.u₂) :
    S.localU₁ K (P.leftD₂ s g c) =
      (localQ S.u₁ (S.n 0) : Matrix (Fin S.u₁) (Fin (S.n 0)) K) *ᵥ
        (P.W₂ s g *ᵥ localQ S.u₂ (S.n 1) c) := by
  rw [leftD₂_eq]
  simp only [Shape.localU₁, LinearMap.comp_apply, LinearMap.add_apply, baseOf_append,
    rightOf_append, map_zero, Matrix.mulVecLin_apply, add_zero]

variable [CharZero K]

/-- The local coordinates of attachment 0 invert its rational placement. -/
@[simp] theorem localU₀_Φ₀ (v : Vec S.u₀ K) :
    S.localU₀ K (S.toA₁ ((S.invPlacement K).Φ₀ *ᵥ v)) = v := by
  rw [toA₁_Φ₀]
  simpa only [Shape.localU₀, LinearMap.comp_apply, LinearMap.add_apply, baseOf_append,
    rightOf_append, funLeft_castAdd_append, Matrix.mulVecLin_apply, appendRight_eq_append]
    using localQ_headCoord_add v

/-- The local coordinates of attachment 2 invert its rational placement. -/
@[simp] theorem localU₂_Φ₂ (v : Vec S.u₂ K) :
    S.localU₂ K (S.toA₁ ((S.invPlacement K).Φ₂ *ᵥ v)) = v := by
  rw [toA₁_Φ₂]
  simpa only [Shape.localU₂, LinearMap.comp_apply, LinearMap.add_apply, baseOf_append,
    rightOf_append, funLeft_natAdd_append, Matrix.mulVecLin_apply, appendRight_eq_append]
    using localQ_headCoord_add v

/-- The local coordinates of attachment 1 invert its rational placement. -/
@[simp] theorem localU₁_Φ₁ (v : Vec S.u₁ K) :
    S.localU₁ K (S.toA₀ ((S.invPlacement K).Φ₁ *ᵥ v)) = v := by
  rw [toA₀_Φ₁]
  simpa only [Shape.localU₁, LinearMap.comp_apply, LinearMap.add_apply, baseOf_append,
    rightOf_append, Matrix.mulVecLin_apply, appendRight_eq_append] using localQ_headCoord_add v

end Values

section Retractions

variable {S : Shape} {K : Type*} [Field K] (P : Params S K)
  (R₀ : Matrix (Fin (S.n 1)) (Fin S.u₀) K) (R₁ : Matrix (Fin (S.n 0)) (Fin S.u₁) K)
  (R₂ : Matrix (Fin (S.n 1)) (Fin S.u₂) K)

@[simp] theorem retract₀_base (x : Vec (S.n 0) K) : S.retract₀ R₁ (S.toA₀ (S.base₀ x)) = x := by
  rw [toA₀_base₀]
  simp only [Shape.retract₀, LinearMap.comp_apply, LinearMap.add_apply, baseOf_append,
    rightOf_append, map_zero, add_zero]

@[simp] theorem retract₁_base (x : Vec (S.n 1) K) :
    S.retract₁ R₀ R₂ (S.toA₁ (S.base₁ x)) = x := by
  rw [toA₁_base₁]
  simp only [Shape.retract₁, LinearMap.comp_apply, LinearMap.add_apply, baseOf_append,
    rightOf_append, map_zero, add_zero]

@[simp] theorem retract₂_base (x : Vec (S.n 2) K) : S.retract₂ K (S.toA₂ (S.base₂ x)) = x := by
  rw [toA₂_base₂]; simp only [Shape.retract₂, baseOf_append]

@[simp] theorem retract₀_leftB₂ (b : Fin (S.t 2)) : S.retract₀ R₁ (S.leftB₂ b) = 0 := by
  rw [leftB₂_eq]
  simp only [Shape.retract₀, LinearMap.comp_apply, LinearMap.add_apply, baseOf_append,
    rightOf_append, map_zero, add_zero]

@[simp] theorem retract₀_leftD₂ (s : Fin 2) (g : Fin (S.n 2)) (c : Fin S.u₂) :
    S.retract₀ R₁ (P.leftD₂ s g c) = P.W₂ s g *ᵥ localQ S.u₂ (S.n 1) c := by
  rw [leftD₂_eq]
  simp only [Shape.retract₀, LinearMap.comp_apply, LinearMap.add_apply, baseOf_append,
    rightOf_append, map_zero, add_zero]

@[simp] theorem retract₂_leftB₀ (b : Fin (S.t 0)) : S.retract₂ K (S.leftB₀ b) = 0 := by
  rw [leftB₀_eq]; simp only [Shape.retract₂, baseOf_append]

@[simp] theorem retract₂_leftD₀ (s : Fin 2) (g : Fin (S.n 0)) (c : Fin S.u₀) :
    S.retract₂ K (P.leftD₀ s g c) = P.W₀ s g *ᵥ localQ S.u₀ (S.n 1) c := by
  rw [leftD₀_eq]; simp only [Shape.retract₂, baseOf_append]

@[simp] theorem retract₂_leftB₁ (b : Fin (S.t 1)) : S.retract₂ K (S.leftB₁ b) = 0 := by
  rw [leftB₁_eq]; simp only [Shape.retract₂, baseOf_append]

@[simp] theorem retract₂_leftD₁ (s : Fin 2) (g : Fin (S.n 1)) (c : Fin S.u₁) :
    S.retract₂ K (P.leftD₁ s g c) = P.W₁ s g *ᵥ localQ S.u₁ (S.n 0) c := by
  rw [leftD₁_eq]; simp only [Shape.retract₂, baseOf_append]

variable [CharZero K]

/-- When `R₁ Q = 1`, the retraction of `A₀` acts on the right factors of attachment 1 as `R₁` on
local vectors. -/
theorem retract₀_Φ₁ (hR₁ : R₁ * (localQ S.u₁ (S.n 0) : Matrix (Fin S.u₁) (Fin (S.n 0)) K) = 1)
    (v : Vec S.u₁ K) : S.retract₀ R₁ (S.toA₀ ((S.invPlacement K).Φ₁ *ᵥ v)) = R₁ *ᵥ v := by
  rw [toA₀_Φ₁]
  simp only [Shape.retract₀, LinearMap.comp_apply, LinearMap.add_apply, baseOf_append,
    rightOf_append, Matrix.mulVecLin_apply, appendRight_eq_append]
  conv_rhs => rw [← localQ_headCoord_add v]
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hR₁, Matrix.one_mulVec]

/-- When `R₀ Q = 1`, the retraction of `A₁` acts on the right factors of attachment 0 as `R₀` on
local vectors. -/
theorem retract₁_Φ₀ (hR₀ : R₀ * (localQ S.u₀ (S.n 1) : Matrix (Fin S.u₀) (Fin (S.n 1)) K) = 1)
    (v : Vec S.u₀ K) : S.retract₁ R₀ R₂ (S.toA₁ ((S.invPlacement K).Φ₀ *ᵥ v)) = R₀ *ᵥ v := by
  rw [toA₁_Φ₀]
  simp only [Shape.retract₁, LinearMap.comp_apply, LinearMap.add_apply, baseOf_append,
    rightOf_append, funLeft_castAdd_append, funLeft_natAdd_append, map_zero,
    Matrix.mulVecLin_apply, appendRight_eq_append, add_zero]
  conv_rhs => rw [← localQ_headCoord_add v]
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hR₀, Matrix.one_mulVec]

/-- When `R₂ Q = 1`, the retraction of `A₁` acts on the right factors of attachment 2 as `R₂` on
local vectors. -/
theorem retract₁_Φ₂ (hR₂ : R₂ * (localQ S.u₂ (S.n 1) : Matrix (Fin S.u₂) (Fin (S.n 1)) K) = 1)
    (v : Vec S.u₂ K) : S.retract₁ R₀ R₂ (S.toA₁ ((S.invPlacement K).Φ₂ *ᵥ v)) = R₂ *ᵥ v := by
  rw [toA₁_Φ₂]
  simp only [Shape.retract₁, LinearMap.comp_apply, LinearMap.add_apply, baseOf_append,
    rightOf_append, funLeft_castAdd_append, funLeft_natAdd_append, map_zero,
    Matrix.mulVecLin_apply, appendRight_eq_append, add_zero]
  conv_rhs => rw [← localQ_headCoord_add v]
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hR₂, Matrix.one_mulVec]

end Retractions

/-! ## Contractions followed by projections -/

section Contractions

variable {K : Type*} [Field K] {a₀ a₁ a₂ t u : ℕ}

/-- The contraction of a tensor in mode 0 by a functional `ψ`, followed by the linear maps `Pk` on
mode 1 and `Pj` on mode 2. The result is a `t × u` matrix whose rows come from mode 2. -/
noncomputable def contractProj₀ (ψ : Vec a₀ K) (Pk : Vec a₁ K →ₗ[K] Vec u K)
    (Pj : Vec a₂ K →ₗ[K] Vec t K) : Tensor a₀ a₁ a₂ K →ₗ[K] Matrix (Fin t) (Fin u) K where
  toFun T := Matrix.of fun b c =>
    T.transform (Matrix.replicateRow (Fin 1) ψ) (LinearMap.toMatrix' Pk) (LinearMap.toMatrix' Pj)
      0 c b
  map_add' T T' := by
    ext b c
    simp only [Tensor.transform_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib,
      Matrix.of_apply, Matrix.add_apply]
  map_smul' x T := by
    ext b c
    simp only [Tensor.transform_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring

/-- `contractProj₀` sends `x ⊗ y ⊗ w` to `(ψ · x) (Pj w) (Pk y)ᵀ`. -/
theorem contractProj₀_pure (ψ : Vec a₀ K) (Pk : Vec a₁ K →ₗ[K] Vec u K)
    (Pj : Vec a₂ K →ₗ[K] Vec t K) (x : Vec a₀ K) (y : Vec a₁ K) (w : Vec a₂ K) :
    contractProj₀ ψ Pk Pj (Tensor.pure x y w) = (ψ ⬝ᵥ x) • Matrix.vecMulVec (Pj w) (Pk y) := by
  ext b c
  simp only [contractProj₀, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Tensor.transform_pure, Tensor.pure, LinearMap.toMatrix'_mulVec,
    Matrix.replicateRow_mulVec_eq_const, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    Function.const_apply]
  ring

/-- The matrix rank of `contractProj₀` is at most the tensor rank. -/
theorem rank_contractProj₀_le (ψ : Vec a₀ K) (Pk : Vec a₁ K →ₗ[K] Vec u K)
    (Pj : Vec a₂ K →ₗ[K] Vec t K) (T : Tensor a₀ a₁ a₂ K) :
    (contractProj₀ ψ Pk Pj T).rank ≤ tensorRank T := by
  set T' := T.transform (Matrix.replicateRow (Fin 1) ψ) (LinearMap.toMatrix' Pk)
    (LinearMap.toMatrix' Pj)
  have h : contractProj₀ ψ Pk Pj T = (T'.contractFirst (Pi.single 0 1))ᵀ := by
    rw [Tensor.contractFirst_single]
    rfl
  rw [h, Matrix.rank_transpose]
  exact (rank_contractFirst_le_tensorRank _ _).trans (tensorRank_transform_le _ _ _ _)

/-- The contraction of a tensor in mode 1 by a functional `ψ`, followed by the linear maps `Pk` on
mode 0 and `Pj` on mode 2. The result is a `t × u` matrix whose rows come from mode 2. -/
noncomputable def contractProj₁ (ψ : Vec a₁ K) (Pk : Vec a₀ K →ₗ[K] Vec u K)
    (Pj : Vec a₂ K →ₗ[K] Vec t K) : Tensor a₀ a₁ a₂ K →ₗ[K] Matrix (Fin t) (Fin u) K where
  toFun T := Matrix.of fun b c =>
    T.transform (LinearMap.toMatrix' Pk) (Matrix.replicateRow (Fin 1) ψ) (LinearMap.toMatrix' Pj)
      c 0 b
  map_add' T T' := by
    ext b c
    simp only [Tensor.transform_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib,
      Matrix.of_apply, Matrix.add_apply]
  map_smul' x T := by
    ext b c
    simp only [Tensor.transform_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring

/-- `contractProj₁` sends `x ⊗ y ⊗ w` to `(ψ · y) (Pj w) (Pk x)ᵀ`. -/
theorem contractProj₁_pure (ψ : Vec a₁ K) (Pk : Vec a₀ K →ₗ[K] Vec u K)
    (Pj : Vec a₂ K →ₗ[K] Vec t K) (x : Vec a₀ K) (y : Vec a₁ K) (w : Vec a₂ K) :
    contractProj₁ ψ Pk Pj (Tensor.pure x y w) = (ψ ⬝ᵥ y) • Matrix.vecMulVec (Pj w) (Pk x) := by
  ext b c
  simp only [contractProj₁, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Tensor.transform_pure, Tensor.pure, LinearMap.toMatrix'_mulVec,
    Matrix.replicateRow_mulVec_eq_const, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    Function.const_apply]
  ring

/-- The matrix rank of `contractProj₁` is at most the tensor rank. -/
theorem rank_contractProj₁_le (ψ : Vec a₁ K) (Pk : Vec a₀ K →ₗ[K] Vec u K)
    (Pj : Vec a₂ K →ₗ[K] Vec t K) (T : Tensor a₀ a₁ a₂ K) :
    (contractProj₁ ψ Pk Pj T).rank ≤ tensorRank T := by
  set T' := T.transform (LinearMap.toMatrix' Pk) (Matrix.replicateRow (Fin 1) ψ)
    (LinearMap.toMatrix' Pj)
  have h : contractProj₁ ψ Pk Pj T = (T'.contractSecond (Pi.single 0 1))ᵀ := by
    rw [Tensor.contractSecond_single]
    rfl
  rw [h, Matrix.rank_transpose]
  exact (rank_contractSecond_le_tensorRank _ _).trans (tensorRank_transform_le _ _ _ _)

/-- The contraction of a tensor in mode 2 by a functional `ψ`, followed by the linear maps `Pj` on
mode 0 and `Pk` on mode 1. The result is a `t × u` matrix whose rows come from mode 0. -/
noncomputable def contractProj₂ (ψ : Vec a₂ K) (Pj : Vec a₀ K →ₗ[K] Vec t K)
    (Pk : Vec a₁ K →ₗ[K] Vec u K) : Tensor a₀ a₁ a₂ K →ₗ[K] Matrix (Fin t) (Fin u) K where
  toFun T := Matrix.of fun b c =>
    T.transform (LinearMap.toMatrix' Pj) (LinearMap.toMatrix' Pk) (Matrix.replicateRow (Fin 1) ψ)
      b c 0
  map_add' T T' := by
    ext b c
    simp only [Tensor.transform_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib,
      Matrix.of_apply, Matrix.add_apply]
  map_smul' x T := by
    ext b c
    simp only [Tensor.transform_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring

/-- `contractProj₂` sends `x ⊗ y ⊗ w` to `(ψ · w) (Pj x) (Pk y)ᵀ`. -/
theorem contractProj₂_pure (ψ : Vec a₂ K) (Pj : Vec a₀ K →ₗ[K] Vec t K)
    (Pk : Vec a₁ K →ₗ[K] Vec u K) (x : Vec a₀ K) (y : Vec a₁ K) (w : Vec a₂ K) :
    contractProj₂ ψ Pj Pk (Tensor.pure x y w) = (ψ ⬝ᵥ w) • Matrix.vecMulVec (Pj x) (Pk y) := by
  ext b c
  simp only [contractProj₂, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Tensor.transform_pure, Tensor.pure, LinearMap.toMatrix'_mulVec,
    Matrix.replicateRow_mulVec_eq_const, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    Function.const_apply]
  ring

/-- The matrix rank of `contractProj₂` is at most the tensor rank. -/
theorem rank_contractProj₂_le (ψ : Vec a₂ K) (Pj : Vec a₀ K →ₗ[K] Vec t K)
    (Pk : Vec a₁ K →ₗ[K] Vec u K) (T : Tensor a₀ a₁ a₂ K) :
    (contractProj₂ ψ Pj Pk T).rank ≤ tensorRank T := by
  set T' := T.transform (LinearMap.toMatrix' Pj) (LinearMap.toMatrix' Pk)
    (Matrix.replicateRow (Fin 1) ψ)
  have h : contractProj₂ ψ Pj Pk T = T'.contractThird (Pi.single 0 1) := by
    rw [Tensor.contractThird_single]
    rfl
  rw [h]
  exact (rank_contractThird_le_tensorRank _ _).trans (tensorRank_transform_le _ _ _ _)

/-- An outer product with a zero right vector is zero. -/
@[simp] theorem vecMulVec_zero_vec {u : ℕ} (w : Vec t K) :
    Matrix.vecMulVec w (0 : Vec u K) = 0 := by
  ext b c
  simp [Matrix.vecMulVec_apply]

/-- An outer product with right vector `Q h` has its rows in the row space of `Qᵀ`:
`w (Q h)ᵀ = (w hᵀ) Qᵀ`. -/
theorem vecMulVec_mulVec_eq {n : ℕ} (w : Vec t K) (h : Vec n K) (Q : Matrix (Fin u) (Fin n) K) :
    Matrix.vecMulVec w (Q *ᵥ h) = Matrix.vecMulVec w h * Qᵀ := by
  ext b c
  simp only [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Contractions

/-! ## The leakage matrix of a contraction -/

section Leakage

variable {K : Type*} [Field K]

/-- The leakage matrix `E_bc = M_bc ((V r_c)_b - l_b)` of a `t × p` signature matrix `V` and a
`t × u` matrix `M`, for right vectors `r_c ∈ K^p` and left values `l ∈ K^t`. -/
def leakageMatrix {t p u : ℕ} (V : Matrix (Fin t) (Fin p) K) (M : Matrix (Fin t) (Fin u) K)
    (r : Fin u → Fin p → K) (l : Fin t → K) : Matrix (Fin t) (Fin u) K :=
  Matrix.of fun b c => M b c * ((V *ᵥ r c) b - l b)

/-- The projected matrices `B_b` and `D_gc`, weighted by the values of `ψ` on their slice vectors,
sum to the leakage matrix with left values `l_b = ψ · zB_b` and right vectors
`(r_c)_g = ψ · zD_gc`. -/
theorem sum_eq_leakageMatrix {t p u a : ℕ} (V : Matrix (Fin t) (Fin p) K)
    (M : Matrix (Fin t) (Fin u) K) (zB : Fin t → Vec a K) (zD : Fin p → Fin u → Vec a K)
    (ψ : Vec a K) :
    ∑ b, (ψ ⬝ᵥ zB b) • Matrix.vecMulVec (Pi.single b 1) (-M b) +
        ∑ g, ∑ c, (ψ ⬝ᵥ zD g c) • Matrix.vecMulVec (fun b => V b g * M b c) (Pi.single c 1) =
      leakageMatrix V M (fun c g => ψ ⬝ᵥ zD g c) (fun b => ψ ⬝ᵥ zB b) := by
  ext b c
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, Pi.single_apply, leakageMatrix, Matrix.of_apply, Matrix.mulVec, dotProduct,
    Pi.neg_apply]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, one_mul, Finset.mem_univ, ite_true,
    Finset.sum_ite_eq]
  rw [mul_sub, Finset.mul_sum]
  have : ∀ x, (∑ i, ψ i * zD x c i) * (V b x * M b c) = M b c * (V b x * ∑ i, ψ i * zD x c i) :=
    fun x => by ring
  simp only [this]
  ring

end Leakage

namespace Params

section ContractResidual

variable {S : Shape} {K : Type*} [Field K] [CharZero K] (P : Params S K)

/-- The contraction of a residual tensor at attachment 0. Contract in mode 0 by `ψ`, project
mode 2 onto `F₀` and take the local coordinates of attachment 0 in mode 1. The result is the
leakage matrix of attachment 0, with left values `ψ · zB_b` and right vectors `(ψ · zD_gc)_g`,
plus a matrix `Z Qᵀ` with rows in the row space of `Qᵀ`. The matrix `Z` collects the terms of
attachment 2. -/
theorem contractProj₀_residual (s : Fin 2) (z₀ : Fin S.labels₀ → Vec S.a₀ K)
    (z₁ : Fin S.labels₁ → Vec S.a₁ K) (z₂ : Fin S.labels₂ → Vec S.a₂ K) (ψ : Vec S.a₀ K) :
    contractProj₀ ψ (S.localU₀ K) (S.projF₀ K) (P.residual (S.invPlacement K) s z₀ z₁ z₂) =
      leakageMatrix (P.V 0) P.M₀ (fun c g => ψ ⬝ᵥ labelVecD z₀ g c)
          (fun b => ψ ⬝ᵥ labelVecB z₀ b) +
        (∑ b, (ψ ⬝ᵥ S.leftB₂ b) •
            Matrix.vecMulVec (S.projF₀ K (labelVecB z₂ b)) (headCoord (-P.M₂ b)) +
          ∑ g, ∑ c, (ψ ⬝ᵥ P.leftD₂ s g c) •
            Matrix.vecMulVec (S.projF₀ K (labelVecD z₂ g c)) (headCoord (Pi.single c 1))) *
          (localQ S.u₀ (S.n 1) : Matrix (Fin S.u₀) (Fin (S.n 1)) K)ᵀ := by
  rw [Params.residual_eq, ← sum_eq_leakageMatrix]
  simp only [Params.baseCore, map_add, map_sum, contractProj₀_pure, Params.rightB₀,
    Placement.rightD₀, Params.rightB₂, Placement.rightD₂, projF₀_base, projF₀_leftB₀,
    projF₀_leftD₀, projF₀_leftB₁, projF₀_leftD₁, localU₀_Φ₀, localU₀_Φ₂, Matrix.zero_vecMulVec,
    smul_zero, Finset.sum_const_zero, zero_add, add_zero, vecMulVec_mulVec_eq, Matrix.add_mul,
    Matrix.sum_mul, Matrix.smul_mul]

/-- The contraction of a residual tensor at attachment 1. Contract in mode 1 by `ψ`, project
mode 2 onto `F₁` and take the local coordinates of attachment 1 in mode 0. The result is the
leakage matrix of attachment 1 plus a matrix `Z Qᵀ`, where `Z` collects the terms of the matrices
`D_gc` of attachment 2. -/
theorem contractProj₁_residual (s : Fin 2) (z₀ : Fin S.labels₀ → Vec S.a₀ K)
    (z₁ : Fin S.labels₁ → Vec S.a₁ K) (z₂ : Fin S.labels₂ → Vec S.a₂ K) (ψ : Vec S.a₁ K) :
    contractProj₁ ψ (S.localU₁ K) (S.projF₁ K) (P.residual (S.invPlacement K) s z₀ z₁ z₂) =
      leakageMatrix (P.V 1) P.M₁ (fun c g => ψ ⬝ᵥ labelVecD z₁ g c)
          (fun b => ψ ⬝ᵥ labelVecB z₁ b) +
        (∑ g, ∑ c, (ψ ⬝ᵥ (S.invPlacement K).rightD₂ c) •
            Matrix.vecMulVec (S.projF₁ K (labelVecD z₂ g c))
              (P.W₂ s g *ᵥ localQ S.u₂ (S.n 1) c)) *
          (localQ S.u₁ (S.n 0) : Matrix (Fin S.u₁) (Fin (S.n 0)) K)ᵀ := by
  rw [Params.residual_eq, ← sum_eq_leakageMatrix]
  simp only [Params.baseCore, map_add, map_sum, contractProj₁_pure, Params.rightB₁,
    Placement.rightD₁, projF₁_base, projF₁_leftB₁, projF₁_leftD₁, projF₁_leftB₀, projF₁_leftD₀,
    localU₁_Φ₁, localU₁_leftB₂, localU₁_leftD₂, Matrix.zero_vecMulVec, vecMulVec_zero_vec,
    smul_zero, Finset.sum_const_zero, zero_add, add_zero, vecMulVec_mulVec_eq,
    Matrix.sum_mul, Matrix.smul_mul]

/-- The contraction of a residual tensor at attachment 2. Contract in mode 2 by `ψ`, project
mode 0 onto `F₂` and take the local coordinates of attachment 2 in mode 1. The result is the
leakage matrix of attachment 2 plus a matrix `Z Qᵀ`, where `Z` collects the terms of
attachment 0. -/
theorem contractProj₂_residual (s : Fin 2) (z₀ : Fin S.labels₀ → Vec S.a₀ K)
    (z₁ : Fin S.labels₁ → Vec S.a₁ K) (z₂ : Fin S.labels₂ → Vec S.a₂ K) (ψ : Vec S.a₂ K) :
    contractProj₂ ψ (S.projF₂ K) (S.localU₂ K) (P.residual (S.invPlacement K) s z₀ z₁ z₂) =
      leakageMatrix (P.V 2) P.M₂ (fun c g => ψ ⬝ᵥ labelVecD z₂ g c)
          (fun b => ψ ⬝ᵥ labelVecB z₂ b) +
        (∑ b, (ψ ⬝ᵥ S.leftB₀ b) •
            Matrix.vecMulVec (S.projF₂ K (labelVecB z₀ b)) (headCoord (-P.M₀ b)) +
          ∑ g, ∑ c, (ψ ⬝ᵥ P.leftD₀ s g c) •
            Matrix.vecMulVec (S.projF₂ K (labelVecD z₀ g c)) (headCoord (Pi.single c 1))) *
          (localQ S.u₂ (S.n 1) : Matrix (Fin S.u₂) (Fin (S.n 1)) K)ᵀ := by
  rw [Params.residual_eq, ← sum_eq_leakageMatrix]
  simp only [Params.baseCore, map_add, map_sum, contractProj₂_pure, Params.rightB₀,
    Placement.rightD₀, Params.rightB₁, Placement.rightD₁, Params.rightB₂, Placement.rightD₂,
    projF₂_base, projF₂_leftB₂, projF₂_leftD₂, projF₂_Φ₁, localU₂_Φ₂, localU₂_Φ₀,
    Matrix.zero_vecMulVec, smul_zero, Finset.sum_const_zero, zero_add, add_zero,
    vecMulVec_mulVec_eq, Matrix.add_mul, Matrix.sum_mul, Matrix.smul_mul]
  abel

end ContractResidual

end Params

/-! ## Agreeing columns -/

section Agreement

variable {K : Type*} [Field K]

/-- The column agreement property of a `t × p` signature matrix `V` and a `t × u` matrix `M` for
`n` columns and rank `ρ`. Let `Q` be the `u × n` matrix with `Q c d = (c + 1)^d`. For all right
vectors `r_c ∈ K^p` and left values `l ∈ K^t` such that the leakage matrix
`E_bc = M_bc ((V r_c)_b - l_b)` has rank at most `ρ` modulo the row space of `Qᵀ`, measured as
`rank [E; Qᵀ] - n`, some set of at least `n` columns has the same right vector. -/
def ColumnAgreement {t p u : ℕ} (V : Matrix (Fin t) (Fin p) K) (M : Matrix (Fin t) (Fin u) K)
    (n ρ : ℕ) : Prop :=
  ∀ (r : Fin u → Fin p → K) (l : Fin t → K),
    (Matrix.fromRows (leakageMatrix V M r l)
        (localQ u n : Matrix (Fin u) (Fin n) K)ᵀ).rank - n ≤ ρ →
      ∃ J : Finset (Fin u), n ≤ J.card ∧ ∀ c ∈ J, ∀ c' ∈ J, r c = r c'

namespace Params

variable {S : Shape} [CharZero K] (P : Params S K) {ρ : ℕ}

/-- Agreeing columns of attachment 0. Suppose that `V₀` and `M₀` have the column agreement property
for `n₁` columns and rank `ρ`, and that a residual tensor of side `s` has rank at most `ρ`. Then
the slice vectors of the matrices `D_gc` of attachment 0 agree on a set of at least `n₁`
columns `c`, for every `g`. -/
theorem exists_common_columns₀ (h : ColumnAgreement (P.V 0) P.M₀ (S.n 1) ρ) (s : Fin 2)
    (z₀ : Fin S.labels₀ → Vec S.a₀ K) (z₁ : Fin S.labels₁ → Vec S.a₁ K)
    (z₂ : Fin S.labels₂ → Vec S.a₂ K)
    (hT : tensorRank (P.residual (S.invPlacement K) s z₀ z₁ z₂) ≤ ρ) :
    ∃ J : Finset (Fin S.u₀), S.n 1 ≤ J.card ∧
      ∀ g, ∀ c ∈ J, ∀ c' ∈ J, labelVecD z₀ g c = labelVecD z₀ g c' := by
  refine exists_common_columns (fun g c => labelVecD z₀ g c) fun ψ => ?_
  have h1 := rank_fromRows_sub_le _ _ _ _ (P.contractProj₀_residual s z₀ z₁ z₂ ψ)
  have h2 := rank_contractProj₀_le ψ (S.localU₀ K) (S.projF₀ K)
    (P.residual (S.invPlacement K) s z₀ z₁ z₂)
  exact h _ _ (h1.trans (h2.trans hT))

/-- Agreeing columns of attachment 1, under the column agreement property of `V₁` and `M₁` for
`n₀` columns and rank `ρ`. -/
theorem exists_common_columns₁ (h : ColumnAgreement (P.V 1) P.M₁ (S.n 0) ρ) (s : Fin 2)
    (z₀ : Fin S.labels₀ → Vec S.a₀ K) (z₁ : Fin S.labels₁ → Vec S.a₁ K)
    (z₂ : Fin S.labels₂ → Vec S.a₂ K)
    (hT : tensorRank (P.residual (S.invPlacement K) s z₀ z₁ z₂) ≤ ρ) :
    ∃ J : Finset (Fin S.u₁), S.n 0 ≤ J.card ∧
      ∀ g, ∀ c ∈ J, ∀ c' ∈ J, labelVecD z₁ g c = labelVecD z₁ g c' := by
  refine exists_common_columns (fun g c => labelVecD z₁ g c) fun ψ => ?_
  have h1 := rank_fromRows_sub_le _ _ _ _ (P.contractProj₁_residual s z₀ z₁ z₂ ψ)
  have h2 := rank_contractProj₁_le ψ (S.localU₁ K) (S.projF₁ K)
    (P.residual (S.invPlacement K) s z₀ z₁ z₂)
  exact h _ _ (h1.trans (h2.trans hT))

/-- Agreeing columns of attachment 2, under the column agreement property of `V₂` and `M₂` for
`n₁` columns and rank `ρ`. -/
theorem exists_common_columns₂ (h : ColumnAgreement (P.V 2) P.M₂ (S.n 1) ρ) (s : Fin 2)
    (z₀ : Fin S.labels₀ → Vec S.a₀ K) (z₁ : Fin S.labels₁ → Vec S.a₁ K)
    (z₂ : Fin S.labels₂ → Vec S.a₂ K)
    (hT : tensorRank (P.residual (S.invPlacement K) s z₀ z₁ z₂) ≤ ρ) :
    ∃ J : Finset (Fin S.u₂), S.n 1 ≤ J.card ∧
      ∀ g, ∀ c ∈ J, ∀ c' ∈ J, labelVecD z₂ g c = labelVecD z₂ g c' := by
  refine exists_common_columns (fun g c => labelVecD z₂ g c) fun ψ => ?_
  have h1 := rank_fromRows_sub_le _ _ _ _ (P.contractProj₂_residual s z₀ z₁ z₂ ψ)
  have h2 := rank_contractProj₂_le ψ (S.projF₂ K) (S.localU₂ K)
    (P.residual (S.invPlacement K) s z₀ z₁ z₂)
  exact h _ _ (h1.trans (h2.trans hT))

end Params

end Agreement

/-! ## The retracted attachment terms -/

section RetractSums

variable {K : Type*} [Field K] {p u n m a : ℕ}

/-- Entry `β` of column `c` of a matrix. -/
theorem mulVec_single_one_apply (R : Matrix (Fin n) (Fin u) K) (c : Fin u) (β : Fin n) :
    (R *ᵥ Pi.single c 1) β = R β c := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private theorem retract_term (w : Fin p → Fin u → Vec a K) (ζ : Fin p → Vec a K)
    (R : Matrix (Fin n) (Fin u) K) (hw : ∀ g c β, R β c • w g c = R β c • ζ g) (g : Fin p)
    (c : Fin u) (α : Fin a) (β : Fin n) : w g c α * R β c = ζ g α * R β c := by
  have := congrFun (hw g c β) α
  simp only [Pi.smul_apply, smul_eq_mul] at this
  rw [mul_comm, this, mul_comm]

/-- The retracted terms of the matrices `D_gc`, with the slice vectors in the first mode. Let `R`
be an `n × u` matrix with `R Q = 1` and let `w g c` be vectors with `R β c • w g c = R β c • ζ g`.
Then `∑ g, ∑ c, w g c ⊗ R e_c ⊗ W_g Q_c` has entries `∑ g, (ζ g)_α (W_g)_γβ`. -/
theorem retract_sum₀ (w : Fin p → Fin u → Vec a K) (ζ : Fin p → Vec a K)
    (R : Matrix (Fin n) (Fin u) K) (hR : R * (localQ u n : Matrix (Fin u) (Fin n) K) = 1)
    (hw : ∀ g c β, R β c • w g c = R β c • ζ g) (W : Fin p → Matrix (Fin m) (Fin n) K) :
    ∑ g, ∑ c, Tensor.pure (w g c) (R *ᵥ Pi.single c 1)
        (W g *ᵥ (localQ u n : Matrix (Fin u) (Fin n) K) c) =
      fun α β γ => ∑ g, ζ g α * W g γ β := by
  funext α β γ
  simp only [Finset.sum_apply, Tensor.pure, mulVec_single_one_apply, retract_term w ζ R hw,
    mul_assoc, ← Finset.mul_sum, sum_mul_mulVec_localQ R hR]

/-- The retracted terms of the matrices `D_gc`, with the slice vectors in the second mode:
`∑ g, ∑ c, R e_c ⊗ w g c ⊗ W_g Q_c` has entries `∑ g, (ζ g)_β (W_g)_γα`. -/
theorem retract_sum₁ (w : Fin p → Fin u → Vec a K) (ζ : Fin p → Vec a K)
    (R : Matrix (Fin n) (Fin u) K) (hR : R * (localQ u n : Matrix (Fin u) (Fin n) K) = 1)
    (hw : ∀ g c β, R β c • w g c = R β c • ζ g) (W : Fin p → Matrix (Fin m) (Fin n) K) :
    ∑ g, ∑ c, Tensor.pure (R *ᵥ Pi.single c 1) (w g c)
        (W g *ᵥ (localQ u n : Matrix (Fin u) (Fin n) K) c) =
      fun α β γ => ∑ g, ζ g β * W g γ α := by
  funext α β γ
  simp only [Finset.sum_apply, Tensor.pure, mulVec_single_one_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← sum_mul_mulVec_localQ R hR (W g) α γ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_comm (R α c), retract_term w ζ R hw]
  ring

/-- The retracted terms of the matrices `D_gc`, with the slice vectors in the third mode:
`∑ g, ∑ c, W_g Q_c ⊗ R e_c ⊗ w g c` has entries `∑ g, (ζ g)_γ (W_g)_αβ`. -/
theorem retract_sum₂ (w : Fin p → Fin u → Vec a K) (ζ : Fin p → Vec a K)
    (R : Matrix (Fin n) (Fin u) K) (hR : R * (localQ u n : Matrix (Fin u) (Fin n) K) = 1)
    (hw : ∀ g c β, R β c • w g c = R β c • ζ g) (W : Fin p → Matrix (Fin m) (Fin n) K) :
    ∑ g, ∑ c, Tensor.pure (W g *ᵥ (localQ u n : Matrix (Fin u) (Fin n) K) c)
        (R *ᵥ Pi.single c 1) (w g c) =
      fun α β γ => ∑ g, ζ g γ * W g α β := by
  funext α β γ
  simp only [Finset.sum_apply, Tensor.pure, mulVec_single_one_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← sum_mul_mulVec_localQ R hR (W g) β α, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  linear_combination (W g *ᵥ (localQ u n : Matrix (Fin u) (Fin n) K) c) α *
    retract_term w ζ R hw g c γ β

end RetractSums

/-! ## Recovery of a modified core -/

section Main

variable {S : Shape} {K : Type*} [Field K] [CharZero K] (P : Params S K) {ρ : ℕ}

/-- Recovery of a modified core from a residual tensor, for every shape. Let `K` be a field of
characteristic zero and let the parameters `P` be such that, at each attachment, the signature
matrix and the matrix `M` have the column agreement property for `n` columns and rank `ρ`, where
`n` is the width of the base of the right mode: `n₁`, `n₀` and `n₁` for attachments 0, 1 and 2.
Then every residual tensor of side `s` of rank at most `ρ`, built with the rational placement,
maps by linear maps on its three modes to a modified core of side `s`. -/
theorem Params.residualRecovery_of_columnAgreement
    (h₀ : ColumnAgreement (P.V 0) P.M₀ (S.n 1) ρ) (h₁ : ColumnAgreement (P.V 1) P.M₁ (S.n 0) ρ)
    (h₂ : ColumnAgreement (P.V 2) P.M₂ (S.n 1) ρ) (s : Fin 2) :
    P.ResidualRecovery (S.invPlacement K) s ρ := by
  intro z₀ z₁ z₂ hT
  obtain ⟨J₀, hJ₀, hz₀⟩ := P.exists_common_columns₀ h₀ s z₀ z₁ z₂ hT
  obtain ⟨J₁, hJ₁, hz₁⟩ := P.exists_common_columns₁ h₁ s z₀ z₁ z₂ hT
  obtain ⟨J₂, hJ₂, hz₂⟩ := P.exists_common_columns₂ h₂ s z₀ z₁ z₂ hT
  obtain ⟨R₀, ζ₀, hR₀, hζ₀⟩ :=
    exists_leftInverse_localQ (fun g c => labelVecD z₀ g c) J₀ hJ₀ hz₀
  obtain ⟨R₁, ζ₁, hR₁, hζ₁⟩ :=
    exists_leftInverse_localQ (fun g c => labelVecD z₁ g c) J₁ hJ₁ hz₁
  obtain ⟨R₂, ζ₂, hR₂, hζ₂⟩ :=
    exists_leftInverse_localQ (fun g c => labelVecD z₂ g c) J₂ hJ₂ hz₂
  refine ⟨Matrix.of fun α g => S.retract₀ R₁ (ζ₀ g) α,
    Matrix.of fun β g => S.retract₁ R₀ R₂ (ζ₁ g) β, Matrix.of fun γ g => S.retract₂ K (ζ₂ g) γ,
    LinearMap.toMatrix' (S.retract₀ R₁), LinearMap.toMatrix' (S.retract₁ R₀ R₂),
    LinearMap.toMatrix' (S.retract₂ K), ?_⟩
  rw [Params.residual_eq]
  simp only [Params.baseCore, tensor_transform_add, Tensor.transform_sum, Tensor.transform_pure,
    LinearMap.toMatrix'_mulVec, retract₀_base, retract₁_base, retract₂_base, Params.rightB₀,
    Placement.rightD₀, Params.rightB₁, Placement.rightD₁, Params.rightB₂, Placement.rightD₂,
    retract₁_Φ₀ R₀ R₂ hR₀, retract₁_Φ₂ R₀ R₂ hR₂, retract₀_Φ₁ R₁ hR₁, retract₂_leftB₀,
    retract₂_leftD₀, retract₂_leftB₁, retract₂_leftD₁, retract₀_leftB₂, retract₀_leftD₂,
    pure_zero_first, pure_zero_third, Finset.sum_const_zero, zero_add]
  rw [retract_sum₀ (fun g c => S.retract₀ R₁ (labelVecD z₀ g c)) (fun g => S.retract₀ R₁ (ζ₀ g))
      R₀ hR₀ (fun g c β => by simp only [← map_smul, hζ₀ g c β]),
    retract_sum₁ (fun g c => S.retract₁ R₀ R₂ (labelVecD z₁ g c))
      (fun g => S.retract₁ R₀ R₂ (ζ₁ g)) R₁ hR₁ (fun g c β => by simp only [← map_smul, hζ₁ g c β]),
    retract_sum₂ (fun g c => S.retract₂ K (labelVecD z₂ g c)) (fun g => S.retract₂ K (ζ₂ g)) R₂
      hR₂ (fun g c β => by simp only [← map_smul, hζ₂ g c β])]
  funext α β γ
  simp only [Params.modifiedCore, Tensor.addSliceTerms, Params.baseSpaceCore,
    Params.mixedSlices₀, Params.mixedSlices₁, Params.mixedSlices₂, Pi.add_apply,
    Finset.sum_apply, Tensor.pure, mulVec_single_one_apply, Matrix.of_apply]

end Main

end OpenTanuki.Additivity.ExplicitPair
