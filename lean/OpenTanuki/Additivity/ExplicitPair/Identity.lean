import OpenTanuki.Additivity.ExplicitPair.Construction
import OpenTanuki.Tensor.Substitution

/-!
# The explicit pair: the joint decomposition

The direct sum of the two tensors of the construction is a sum of `q + 2H` pure tensors, where
`H` is the number of extra slices of one side. The decomposition consists of the `q` terms
`⊗_i (x 0 i h ⊕ x 1 i h)` of the shared tensor `P` and, for each side `s` and each attachment `i`,
one term for each attachment matrix: `(a_b - ∑ g, V b g e_g) ⊗_i B_b` and `(a_gc - e_g) ⊗_i D_gc`,
where `a` is the label coordinate on side `s` and `e_g` is the base coordinate vector of mode `i`
on the opposite side.

The proof is the cancellation argument. The diagonal blocks of `P` are the two scaled cores and its
six mixed blocks are the blocks with one mode on the opposite side. By the graph identity
`∑ b, V b g B_b + ∑ c, D_gc = W_g Qᵀ`, the opposite-side parts of the attachment terms of side `s`
and attachment `i` sum to minus the mixed block of `P` with mode `i` on the opposite side. The
identity holds for every value of the parameters, provided the placement satisfies `Φ Q = λ ι`,
where `λ` is the scale of the core and `ι` is the inclusion of the base. Hence the direct sum has
rank at most `q + 2H` over every commutative ring.
-/

namespace OpenTanuki.Additivity.ExplicitPair

open Finset Matrix

variable {R : Type*} [CommRing R]

/-! ## Linearity of pure tensors -/

section Pure

variable {m n k : ℕ}

/-- A pure tensor is additive in its first factor. -/
theorem pure_add_left (a a' : Vec m R) (b : Vec n R) (c : Vec k R) :
    Tensor.pure (a + a') b c = Tensor.pure a b c + Tensor.pure a' b c := by
  funext i j o
  simp [Tensor.pure, add_mul]

/-- A pure tensor is additive in its second factor. -/
theorem pure_add_mid (a : Vec m R) (b b' : Vec n R) (c : Vec k R) :
    Tensor.pure a (b + b') c = Tensor.pure a b c + Tensor.pure a b' c := by
  funext i j o
  simp [Tensor.pure, mul_add, add_mul]

/-- A pure tensor is additive in its third factor. -/
theorem pure_add_right (a : Vec m R) (b : Vec n R) (c c' : Vec k R) :
    Tensor.pure a b (c + c') = Tensor.pure a b c + Tensor.pure a b c' := by
  funext i j o
  simp [Tensor.pure, mul_add]

/-- A pure tensor respects differences in its first factor. -/
theorem pure_sub_left (a a' : Vec m R) (b : Vec n R) (c : Vec k R) :
    Tensor.pure (a - a') b c = Tensor.pure a b c - Tensor.pure a' b c := by
  funext i j o
  simp [Tensor.pure, sub_mul]

/-- A scalar in the first factor of a pure tensor multiplies the tensor. -/
theorem pure_smul_left (x : R) (a : Vec m R) (b : Vec n R) (c : Vec k R) :
    Tensor.pure (x • a) b c = x • Tensor.pure a b c := by
  funext i j o
  simp [Tensor.pure, mul_assoc]

/-- A scalar in the third factor of a pure tensor multiplies the tensor. -/
theorem pure_smul_right (x : R) (a : Vec m R) (b : Vec n R) (c : Vec k R) :
    Tensor.pure a b (x • c) = x • Tensor.pure a b c := by
  funext i j o
  simp only [Tensor.pure, Pi.smul_apply, smul_eq_mul]
  ring

end Pure

/-! ## The graph identity -/

/-- The graph identity, entry by entry. Let `B_b` have first factor `F b` and right factor
`rB b = -∑ c, M b c rD c`, and let `D_gc` have first factor
`∑ h, (y h)_g (w h)_c xj h + ∑ b, V b g M b c F b` and right factor `rD c`. If
`∑ c, (w h)_c rD c = λ xk h` for every `h`, then `∑ b, V b g B_b + ∑ c, D_gc` is the matrix
`λ ∑ h, (y h)_g xj h ⊗ xk h`. -/
theorem graph_entry {q p t u dJ dK : ℕ} (sc : R) (F : Fin t → Vec dJ R)
    (lD : Fin p → Fin u → Vec dJ R) (rB : Fin t → Vec dK R) (rD : Fin u → Vec dK R)
    (V : Matrix (Fin t) (Fin p) R) (M : Matrix (Fin t) (Fin u) R)
    (y : Fin q → Vec p R) (xj : Fin q → Vec dJ R) (xk : Fin q → Vec dK R) (w : Fin q → Vec u R)
    (hleft : ∀ g c, lD g c = ∑ h, (y h g * w h c) • xj h + ∑ b, (V b g * M b c) • F b)
    (hB : ∀ b, rB b = -∑ c, M b c • rD c)
    (hw : ∀ h, ∑ c, w h c • rD c = sc • xk h) (g : Fin p) (β : Fin dJ) (γ : Fin dK) :
    ∑ b, V b g * (F b β * rB b γ) + ∑ c, lD g c β * rD c γ =
      ∑ h, y h g * xj h β * (sc * xk h γ) := by
  have hw' : ∀ h, sc * xk h γ = ∑ c, w h c * rD c γ := fun h => by
    simpa [Finset.sum_apply] using (congrFun (hw h) γ).symm
  simp only [hleft, hB, hw', Pi.add_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_neg,
    Finset.sum_neg_distrib]
  have e1 : ∑ c, ∑ b, V b g * M b c * F b β * rD c γ =
      ∑ b, ∑ c, V b g * (F b β * (M b c * rD c γ)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  have e2 : ∑ c, ∑ h, y h g * w h c * xj h β * rD c γ =
      ∑ h, ∑ c, y h g * xj h β * (w h c * rD c γ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun c _ => by ring
  rw [e1, e2]
  ring

/-- The graph identity for the terms of one attachment. With the hypotheses of `graph_entry`,
the terms with slice factors `∑ g, V b g E g` for `B_b` and `E g` for `D_gc` sum to
`λ ∑ h, (∑ g, (y h)_g E g) ⊗ xj h ⊗ xk h`. -/
theorem localTerms_graph {q p t u dI dJ dK : ℕ} (sc : R)
    (E : Fin p → Vec dI R) (F : Fin t → Vec dJ R) (lD : Fin p → Fin u → Vec dJ R)
    (rB : Fin t → Vec dK R) (rD : Fin u → Vec dK R)
    (V : Matrix (Fin t) (Fin p) R) (M : Matrix (Fin t) (Fin u) R)
    (y : Fin q → Vec p R) (xj : Fin q → Vec dJ R) (xk : Fin q → Vec dK R) (w : Fin q → Vec u R)
    (hleft : ∀ g c, lD g c = ∑ h, (y h g * w h c) • xj h + ∑ b, (V b g * M b c) • F b)
    (hB : ∀ b, rB b = -∑ c, M b c • rD c)
    (hw : ∀ h, ∑ c, w h c • rD c = sc • xk h) :
    localTerms (fun b => ∑ g, V b g • E g) (fun g _ => E g) F lD rB rD =
      sc • ∑ h, Tensor.pure (∑ g, y h g • E g) (xj h) (xk h) := by
  funext α β γ
  have key := graph_entry sc F lD rB rD V M y xj xk w hleft hB hw
  have lhs : localTerms (fun b => ∑ g, V b g • E g) (fun g _ => E g) F lD rB rD α β γ =
      ∑ g, E g α * (∑ b, V b g * (F b β * rB b γ) + ∑ c, lD g c β * rD c γ) := by
    simp only [localTerms, Tensor.pure, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := univ) (t := univ) (f := fun b g => _)]
    congr 1
    · exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun b _ => by ring
    · exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun c _ => by ring
  rw [lhs]
  simp only [key, Tensor.pure, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun g _ => by ring

/-- The terms of one attachment are additive in the slice factors. -/
theorem localTerms_sub {t p u dI dJ dK : ℕ} (A A' : Fin t → Vec dI R) (D D' : Fin p → Fin u → Vec dI R)
    (lB : Fin t → Vec dJ R) (lD : Fin p → Fin u → Vec dJ R) (rB : Fin t → Vec dK R)
    (rD : Fin u → Vec dK R) :
    localTerms (fun b => A b - A' b) (fun g c => D g c - D' g c) lB lD rB rD =
      localTerms A D lB lD rB rD - localTerms A' D' lB lD rB rD := by
  simp only [localTerms, pure_sub_left, Finset.sum_sub_distrib]
  abel

/-! ## Linear coordinate embeddings -/

section Embeddings

variable {a b c d : ℕ}

/-- The inclusion of the first block of coordinates, `v ↦ (v, 0)`. -/
def appendLeft : Vec a R →ₗ[R] Vec (a + b) R where
  toFun v := Fin.append v 0
  map_add' v w := by
    funext i
    induction i using Fin.addCases <;> simp
  map_smul' x v := by
    funext i
    induction i using Fin.addCases <;> simp

/-- The inclusion of the second block of coordinates, `v ↦ (0, v)`. -/
def appendRight : Vec b R →ₗ[R] Vec (a + b) R where
  toFun v := Fin.append 0 v
  map_add' v w := by
    funext i
    induction i using Fin.addCases <;> simp
  map_smul' x v := by
    funext i
    induction i using Fin.addCases <;> simp

/-- A base vector is the image of three inclusions of first blocks. -/
theorem baseVec_eq (v : Vec a R) :
    (baseVec v : Vec (a + b + c + d) R) = appendLeft (appendLeft (appendLeft v)) := rfl

/-- The base of mode 0 is placed by three inclusions of first blocks. -/
theorem base₀_eq (S : Shape) (v : Vec (S.n 0) R) :
    S.base₀ v = appendLeft (appendLeft (appendLeft v)) := rfl

/-- The base of mode 1 is placed by three inclusions of first blocks. -/
theorem base₁_eq (S : Shape) (v : Vec (S.n 1) R) :
    S.base₁ v = appendLeft (appendLeft (appendLeft v)) := rfl

/-- The base of mode 2 is placed by three inclusions of first blocks. -/
theorem base₂_eq (S : Shape) (v : Vec (S.n 2) R) :
    S.base₂ v = appendLeft (appendLeft (appendLeft v)) := rfl

/-- A vector is the sum of its coordinates times the coordinate vectors. -/
theorem sum_smul_single {u : ℕ} (v : Vec u R) : ∑ i, v i • (Pi.single i 1 : Vec u R) = v :=
  (pi_eq_sum_univ' v).symm

/-- A matrix applied to a vector is the combination of its columns. -/
theorem sum_smul_mulVec_single {u e : ℕ} (Φ : Matrix (Fin e) (Fin u) R) (v : Vec u R) :
    ∑ i, v i • (Φ *ᵥ Pi.single i 1) = Φ *ᵥ v := by
  conv_rhs => rw [← sum_smul_single v]
  rw [Matrix.mulVec_sum]
  simp [Matrix.mulVec_smul]

/-- A linear embedding of a combination of coordinate vectors. -/
theorem sum_smul_map_single {u e : ℕ} (φ : Vec u R →ₗ[R] Vec e R) (v : Vec u R) :
    ∑ i, v i • φ (Pi.single i 1) = φ v := by
  conv_rhs => rw [← sum_smul_single v]
  simp [map_sum, map_smul]

/-- A mixed slice applied to a vector. -/
theorem mixedSlice_mulVec {q p a' b' : ℕ} (y : Fin q → Vec p R) (xj : Fin q → Vec a' R)
    (xk : Fin q → Vec b' R) (g : Fin p) (v : Vec b' R) :
    mixedSlice y xj xk g *ᵥ v = ∑ h, (y h g * (xk h ⬝ᵥ v)) • xj h := by
  funext β
  simp only [Matrix.mulVec, dotProduct, mixedSlice, Matrix.of_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun γ _ => by ring

/-- The first factor of `D_gc`, expanded over the terms of the mixed slice. -/
theorem leftD_mixedSlice {q p t u n a' dJ : ℕ} (baseJ : Vec a' R → Vec dJ R)
    (φ : Vec a' R →ₗ[R] Vec dJ R) (hφ : baseJ = φ) (y : Fin q → Vec p R) (xj : Fin q → Vec a' R) (xk : Fin q → Vec n R)
    (Q : Matrix (Fin u) (Fin n) R) (V : Matrix (Fin t) (Fin p) R) (M : Matrix (Fin t) (Fin u) R)
    (F : Fin t → Vec dJ R) (g : Fin p) (c : Fin u) :
    leftD baseJ (mixedSlice y xj xk) Q V M F g c =
      ∑ h, (y h g * (Q *ᵥ xk h) c) • baseJ (xj h) + ∑ b, (V b g * M b c) • F b := by
  subst hφ
  simp only [leftD, mixedSlice_mulVec, map_sum, map_smul]
  congr 1
  exact Finset.sum_congr rfl fun h _ => by
    rw [Matrix.mulVec, dotProduct_comm]

end Embeddings

/-! ## The two diagonal blocks of a direct sum -/

section Sides

variable {m n k : ℕ}

/-- The inclusion of side `s` in the coordinates of a direct sum of two spaces of the same
dimension: the first block for `s = 0` and the second block for `s = 1`. -/
def sideVec (s : Fin 2) : Vec m R →ₗ[R] Vec (m + m) R := if s = 0 then appendLeft else appendRight

/-- Side 0 is the first block. -/
theorem sideVec_zero : (sideVec 0 : Vec m R →ₗ[R] Vec (m + m) R) = appendLeft := by
  simp [sideVec]

/-- Side 1 is the second block. -/
theorem sideVec_one : (sideVec 1 : Vec m R →ₗ[R] Vec (m + m) R) = appendRight := by
  simp [sideVec]

/-- A tensor placed in the diagonal block of side `s` of a direct sum of two tensors of the same
format. -/
def embedSide (s : Fin 2) (T : Tensor m n k R) : Tensor (m + m) (n + n) (k + k) R :=
  if s = 0 then T.directSum 0 else (0 : Tensor m n k R).directSum T

/-- A direct sum is the sum of its two diagonal blocks. -/
theorem directSum_eq_embedSide (T T' : Tensor m n k R) :
    T.directSum T' = embedSide 0 T + embedSide 1 T' := by
  funext i j o
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    induction o using Fin.addCases <;> simp [embedSide, Tensor.directSum, -Fin.natAdd_eq_addNat]

/-- Placing tensors on one side of a direct sum is additive. -/
theorem embedSide_add (s : Fin 2) (T T' : Tensor m n k R) :
    embedSide s (T + T') = embedSide s T + embedSide s T' := by
  fin_cases s <;>
  · funext i j o
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      induction o using Fin.addCases <;> simp [embedSide, Tensor.directSum, -Fin.natAdd_eq_addNat]

/-- The zero tensor placed on one side is zero. -/
theorem embedSide_zero (s : Fin 2) : embedSide s (0 : Tensor m n k R) = 0 := by
  fin_cases s <;>
  · funext i j o
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      induction o using Fin.addCases <;> simp [embedSide, Tensor.directSum, -Fin.natAdd_eq_addNat]

/-- Placing tensors on one side of a direct sum respects differences. -/
theorem embedSide_sub (s : Fin 2) (T T' : Tensor m n k R) :
    embedSide s (T - T') = embedSide s T - embedSide s T' := by
  fin_cases s <;>
  · funext i j o
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      induction o using Fin.addCases <;> simp [embedSide, Tensor.directSum, -Fin.natAdd_eq_addNat]

/-- Placing tensors on one side of a direct sum commutes with scalars. -/
theorem embedSide_smul (s : Fin 2) (x : R) (T : Tensor m n k R) :
    embedSide s (x • T) = x • embedSide s T := by
  fin_cases s <;>
  · funext i j o
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      induction o using Fin.addCases <;> simp [embedSide, Tensor.directSum, -Fin.natAdd_eq_addNat]

/-- Placing tensors on one side of a direct sum commutes with finite sums. -/
theorem embedSide_sum {ι : Type*} (s : Fin 2) (A : Finset ι) (T : ι → Tensor m n k R) :
    embedSide s (∑ x ∈ A, T x) = ∑ x ∈ A, embedSide s (T x) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [embedSide_zero]
  | insert x A hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, embedSide_add, ih]

/-- A pure tensor placed on side `s` is the pure tensor of its factors placed on side `s`. -/
theorem embedSide_pure (s : Fin 2) (a : Vec m R) (b : Vec n R) (c : Vec k R) :
    embedSide s (Tensor.pure a b c) = Tensor.pure (sideVec s a) (sideVec s b) (sideVec s c) := by
  fin_cases s <;>
  · funext i j o
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      induction o using Fin.addCases <;>
      simp [embedSide, sideVec, appendLeft, appendRight, Tensor.directSum, Tensor.pure,
        -Fin.natAdd_eq_addNat]

/-- Placing a tensor on one side commutes with cycling the modes. -/
theorem embedSide_cycle (s : Fin 2) (T : Tensor m n k R) :
    embedSide s T.cycle = (embedSide s T).cycle := by
  fin_cases s <;>
  · funext i j o
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      induction o using Fin.addCases <;> simp [embedSide, Tensor.directSum, Tensor.cycle, -Fin.natAdd_eq_addNat]

/-- Placing a tensor on one side commutes with exchanging the first two modes. -/
theorem embedSide_swap (s : Fin 2) (T : Tensor m n k R) :
    embedSide s T.swap = (embedSide s T).swap := by
  fin_cases s <;>
  · funext i j o
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      induction o using Fin.addCases <;> simp [embedSide, Tensor.directSum, Tensor.swap, -Fin.natAdd_eq_addNat]

/-- The terms of one attachment, placed on side `s`, are the terms of the attachment with all
factors placed on side `s`. -/
theorem embedSide_localTerms {t p u : ℕ} (s : Fin 2) (A : Fin t → Vec m R)
    (D : Fin p → Fin u → Vec m R) (lB : Fin t → Vec n R) (lD : Fin p → Fin u → Vec n R)
    (rB : Fin t → Vec k R) (rD : Fin u → Vec k R) :
    embedSide s (localTerms A D lB lD rB rD) =
      localTerms (fun b => sideVec s (A b)) (fun g c => sideVec s (D g c))
        (fun b => sideVec s (lB b)) (fun g c => sideVec s (lD g c))
        (fun b => sideVec s (rB b)) (fun c => sideVec s (rD c)) := by
  simp only [localTerms, embedSide_add, embedSide_sum, embedSide_pure]

end Sides

/-! ## The joint decomposition -/

namespace Params

variable {S : Shape} (P : Params S R) (L : Placement S R)

/-- The `q` terms of the shared tensor `P = ∑ h, ⊗_i (x 0 i h ⊕ x 1 i h)`, multiplied by the
scale of the cores. -/
def jointCore : Tensor (S.dim₀ + S.dim₀) (S.dim₁ + S.dim₁) (S.dim₂ + S.dim₂) R :=
  L.scale • ∑ h, Tensor.pure (sideVec 0 (S.base₀ (P.x 0 0 h)) + sideVec 1 (S.base₀ (P.x 1 0 h)))
    (sideVec 0 (S.base₁ (P.x 0 1 h)) + sideVec 1 (S.base₁ (P.x 1 1 h)))
    (sideVec 0 (S.base₂ (P.x 0 2 h)) + sideVec 1 (S.base₂ (P.x 1 2 h)))

/-- The terms of the joint decomposition for attachment 0 on side `s`:
`(a_b - ∑ g, V b g e_g) ⊗_0 B_b` and `(a_gc - e_g) ⊗_0 D_gc`, where `e_g` lies in the base of
mode 0 on the opposite side. -/
def joint₀ (s : Fin 2) : Tensor (S.dim₀ + S.dim₀) (S.dim₁ + S.dim₁) (S.dim₂ + S.dim₂) R :=
  (localTerms
    (fun b => sideVec s (labelVec (labelB b) : Vec S.dim₀ R) -
      ∑ g, P.V 0 b g • sideVec (opp s) (S.base₀ (Pi.single g 1)))
    (fun g c => sideVec s (labelVec (labelD g c) : Vec S.dim₀ R) -
      sideVec (opp s) (S.base₀ (Pi.single g 1)))
    (fun b => sideVec s (S.F₀ b))
    (fun g c => sideVec s (leftD S.base₂ (P.W₀ s) (localQ S.u₀ (S.n 1)) (P.V 0) P.M₀ S.F₀ g c))
    (fun b => sideVec s (L.Φ₀ *ᵥ -P.M₀ b))
    (fun c => sideVec s (L.Φ₀ *ᵥ Pi.single c 1))).swap.cycle

/-- The terms of the joint decomposition for attachment 1 on side `s`. -/
def joint₁ (s : Fin 2) : Tensor (S.dim₀ + S.dim₀) (S.dim₁ + S.dim₁) (S.dim₂ + S.dim₂) R :=
  (localTerms
    (fun b => sideVec s (labelVec (labelB b) : Vec S.dim₁ R) -
      ∑ g, P.V 1 b g • sideVec (opp s) (S.base₁ (Pi.single g 1)))
    (fun g c => sideVec s (labelVec (labelD g c) : Vec S.dim₁ R) -
      sideVec (opp s) (S.base₁ (Pi.single g 1)))
    (fun b => sideVec s (S.F₁ b))
    (fun g c => sideVec s (leftD S.base₂ (P.W₁ s) (localQ S.u₁ (S.n 0)) (P.V 1) P.M₁ S.F₁ g c))
    (fun b => sideVec s (L.Φ₁ *ᵥ -P.M₁ b))
    (fun c => sideVec s (L.Φ₁ *ᵥ Pi.single c 1))).cycle.cycle

/-- The terms of the joint decomposition for attachment 2 on side `s`. -/
def joint₂ (s : Fin 2) : Tensor (S.dim₀ + S.dim₀) (S.dim₁ + S.dim₁) (S.dim₂ + S.dim₂) R :=
  (localTerms
    (fun b => sideVec s (labelVec (labelB b) : Vec S.dim₂ R) -
      ∑ g, P.V 2 b g • sideVec (opp s) (S.base₂ (Pi.single g 1)))
    (fun g c => sideVec s (labelVec (labelD g c) : Vec S.dim₂ R) -
      sideVec (opp s) (S.base₂ (Pi.single g 1)))
    (fun b => sideVec s (S.F₂ b))
    (fun g c => sideVec s (leftD S.base₀ (P.W₂ s) (localQ S.u₂ (S.n 1)) (P.V 2) P.M₂ S.F₂ g c))
    (fun b => sideVec s (L.Φ₂ *ᵥ -P.M₂ b))
    (fun c => sideVec s (L.Φ₂ *ᵥ Pi.single c 1))).cycle

/-- The mixed block of `P` with mode 0 on the opposite side of `s`. -/
def mixed₀ (s : Fin 2) : Tensor (S.dim₀ + S.dim₀) (S.dim₁ + S.dim₁) (S.dim₂ + S.dim₂) R :=
  L.scale • ∑ h, Tensor.pure (sideVec (opp s) (S.base₀ (P.x (opp s) 0 h)))
    (sideVec s (S.base₁ (P.x s 1 h))) (sideVec s (S.base₂ (P.x s 2 h)))

/-- The mixed block of `P` with mode 1 on the opposite side of `s`. -/
def mixed₁ (s : Fin 2) : Tensor (S.dim₀ + S.dim₀) (S.dim₁ + S.dim₁) (S.dim₂ + S.dim₂) R :=
  L.scale • ∑ h, Tensor.pure (sideVec s (S.base₀ (P.x s 0 h)))
    (sideVec (opp s) (S.base₁ (P.x (opp s) 1 h))) (sideVec s (S.base₂ (P.x s 2 h)))

/-- The mixed block of `P` with mode 2 on the opposite side of `s`. -/
def mixed₂ (s : Fin 2) : Tensor (S.dim₀ + S.dim₀) (S.dim₁ + S.dim₁) (S.dim₂ + S.dim₂) R :=
  L.scale • ∑ h, Tensor.pure (sideVec s (S.base₀ (P.x s 0 h)))
    (sideVec s (S.base₁ (P.x s 1 h))) (sideVec (opp s) (S.base₂ (P.x (opp s) 2 h)))

end Params

/-! ## Reorienting sums of tensors -/

section Orientation

variable {m n k : ℕ}

/-- Exchanging the first two modes respects differences. -/
theorem swap_sub (T T' : Tensor m n k R) : (T - T').swap = T.swap - T'.swap := rfl

/-- Cycling the modes respects differences. -/
theorem cycle_sub (T T' : Tensor m n k R) : (T - T').cycle = T.cycle - T'.cycle := rfl

/-- Exchanging the first two modes commutes with scalars. -/
theorem swap_smul (x : R) (T : Tensor m n k R) : (x • T).swap = x • T.swap := rfl

/-- Cycling the modes commutes with scalars. -/
theorem cycle_smul (x : R) (T : Tensor m n k R) : (x • T).cycle = x • T.cycle := rfl

end Orientation

/-- The side opposite to side 0 is side 1. -/
theorem opp_zero : opp 0 = 1 := rfl

/-- The side opposite to side 1 is side 0. -/
theorem opp_one : opp 1 = 0 := rfl

namespace Placement

variable {S : Shape} (L : Placement S R)

/-- The placement is compatible with the cores: each coordinate change maps the image `Q v` of a
base vector `v` to `scale · v` in the ambient base. -/
def Compatible : Prop :=
  (∀ v, L.Φ₀ *ᵥ (localQ S.u₀ (S.n 1) *ᵥ v) = L.scale • S.base₁ v) ∧
  (∀ v, L.Φ₁ *ᵥ (localQ S.u₁ (S.n 0) *ᵥ v) = L.scale • S.base₀ v) ∧
  (∀ v, L.Φ₂ *ᵥ (localQ S.u₂ (S.n 1) *ᵥ v) = L.scale • S.base₁ v)

end Placement

/-- The coordinate changes applied to the rows of `-M`. -/
theorem sideVec_mulVec_neg {u e t : ℕ} (s : Fin 2) (Φ : Matrix (Fin e) (Fin u) R)
    (M : Matrix (Fin t) (Fin u) R) (b : Fin t) :
    sideVec s (Φ *ᵥ -M b) = -∑ c, M b c • sideVec s (Φ *ᵥ Pi.single c 1) := by
  rw [Matrix.mulVec_neg, map_neg, ← sum_smul_mulVec_single Φ (M b), map_sum]
  simp only [map_smul]

/-- The coordinate change applied to the image of a base vector. -/
theorem sum_smul_sideVec_mulVec {u e n : ℕ} (s : Fin 2) (Φ : Matrix (Fin e) (Fin u) R)
    (Q : Matrix (Fin u) (Fin n) R) (sc : R) (base : Vec n R → Vec e R)
    (hΦ : ∀ v, Φ *ᵥ (Q *ᵥ v) = sc • base v) (v : Vec n R) :
    ∑ c, (Q *ᵥ v) c • sideVec s (Φ *ᵥ Pi.single c 1) = sc • sideVec s (base v) := by
  rw [← map_smul, ← hΦ, ← sum_smul_mulVec_single Φ (Q *ᵥ v), map_sum]
  simp only [map_smul]

/-- A combination of opposite base coordinate vectors. -/
theorem sum_smul_sideVec_base {p e : ℕ} (s : Fin 2) (base : Vec p R → Vec e R)
    (φ : Vec p R →ₗ[R] Vec e R) (hφ : base = φ) (y : Vec p R) :
    ∑ g, y g • sideVec s (base (Pi.single g 1)) = sideVec s (base y) := by
  subst hφ
  exact sum_smul_map_single ((sideVec s).comp φ) y

namespace Params

variable {S : Shape} (P : Params S R) (L : Placement S R)

/-- For attachment 0, the joint terms of side `s` are the extra slices of side `s` minus the mixed
block of `P` with mode 0 on the opposite side. -/
theorem joint₀_eq (hc : L.Compatible) (s : Fin 2) :
    P.joint₀ L s = embedSide s (P.slices₀ L s) - P.mixed₀ L s := by
  have hg := localTerms_graph L.scale (fun g => sideVec (opp s) (S.base₀ (Pi.single g 1)))
    (fun b => sideVec s (S.F₀ b))
    (fun g c => sideVec s (leftD S.base₂ (P.W₀ s) (localQ S.u₀ (S.n 1)) (P.V 0) P.M₀ S.F₀ g c))
    (fun b => sideVec s (L.Φ₀ *ᵥ -P.M₀ b)) (fun c => sideVec s (L.Φ₀ *ᵥ Pi.single c 1))
    (P.V 0) P.M₀ (fun h => P.x (opp s) 0 h) (fun h => sideVec s (S.base₂ (P.x s 2 h)))
    (fun h => sideVec s (S.base₁ (P.x s 1 h))) (fun h => localQ S.u₀ (S.n 1) *ᵥ P.x s 1 h)
    (fun g c => by
      rw [show P.W₀ s = mixedSlice (fun h => P.x (opp s) 0 h) (fun h => P.x s 2 h)
          (fun h => P.x s 1 h) from rfl,
        leftD_mixedSlice S.base₂ (appendLeft.comp (appendLeft.comp appendLeft)) rfl]
      simp only [map_add, map_sum, map_smul])
    (fun b => sideVec_mulVec_neg s L.Φ₀ P.M₀ b)
    (fun h => sum_smul_sideVec_mulVec s L.Φ₀ _ L.scale S.base₁ hc.1 _)
  have hE : ∀ h, ∑ g, P.x (opp s) 0 h g • sideVec (opp s) (S.base₀ (Pi.single g 1)) =
      sideVec (opp s) (S.base₀ (P.x (opp s) 0 h)) := fun h =>
    sum_smul_sideVec_base (opp s) S.base₀ (appendLeft.comp (appendLeft.comp appendLeft)) rfl _
  unfold Params.joint₀ Params.slices₀ Params.mixed₀
  rw [localTerms_sub, hg, ← embedSide_localTerms, embedSide_cycle, embedSide_swap, swap_sub,
    cycle_sub, swap_smul, cycle_smul, Tensor.swap_sum, Tensor.cycle_sum]
  simp only [hE, Tensor.swap_pure, Tensor.cycle_pure]

/-- For attachment 1, the joint terms of side `s` are the extra slices of side `s` minus the mixed
block of `P` with mode 1 on the opposite side. -/
theorem joint₁_eq (hc : L.Compatible) (s : Fin 2) :
    P.joint₁ L s = embedSide s (P.slices₁ L s) - P.mixed₁ L s := by
  have hg := localTerms_graph L.scale (fun g => sideVec (opp s) (S.base₁ (Pi.single g 1)))
    (fun b => sideVec s (S.F₁ b))
    (fun g c => sideVec s (leftD S.base₂ (P.W₁ s) (localQ S.u₁ (S.n 0)) (P.V 1) P.M₁ S.F₁ g c))
    (fun b => sideVec s (L.Φ₁ *ᵥ -P.M₁ b)) (fun c => sideVec s (L.Φ₁ *ᵥ Pi.single c 1))
    (P.V 1) P.M₁ (fun h => P.x (opp s) 1 h) (fun h => sideVec s (S.base₂ (P.x s 2 h)))
    (fun h => sideVec s (S.base₀ (P.x s 0 h))) (fun h => localQ S.u₁ (S.n 0) *ᵥ P.x s 0 h)
    (fun g c => by
      rw [show P.W₁ s = mixedSlice (fun h => P.x (opp s) 1 h) (fun h => P.x s 2 h)
          (fun h => P.x s 0 h) from rfl,
        leftD_mixedSlice S.base₂ (appendLeft.comp (appendLeft.comp appendLeft)) rfl]
      simp only [map_add, map_sum, map_smul])
    (fun b => sideVec_mulVec_neg s L.Φ₁ P.M₁ b)
    (fun h => sum_smul_sideVec_mulVec s L.Φ₁ _ L.scale S.base₀ hc.2.1 _)
  have hE : ∀ h, ∑ g, P.x (opp s) 1 h g • sideVec (opp s) (S.base₁ (Pi.single g 1)) =
      sideVec (opp s) (S.base₁ (P.x (opp s) 1 h)) := fun h =>
    sum_smul_sideVec_base (opp s) S.base₁ (appendLeft.comp (appendLeft.comp appendLeft)) rfl _
  unfold Params.joint₁ Params.slices₁ Params.mixed₁
  rw [localTerms_sub, hg, ← embedSide_localTerms, embedSide_cycle, embedSide_cycle, cycle_sub,
    cycle_sub, cycle_smul, cycle_smul, Tensor.cycle_sum, Tensor.cycle_sum]
  simp only [hE, Tensor.cycle_pure]

/-- For attachment 2, the joint terms of side `s` are the extra slices of side `s` minus the mixed
block of `P` with mode 2 on the opposite side. -/
theorem joint₂_eq (hc : L.Compatible) (s : Fin 2) :
    P.joint₂ L s = embedSide s (P.slices₂ L s) - P.mixed₂ L s := by
  have hg := localTerms_graph L.scale (fun g => sideVec (opp s) (S.base₂ (Pi.single g 1)))
    (fun b => sideVec s (S.F₂ b))
    (fun g c => sideVec s (leftD S.base₀ (P.W₂ s) (localQ S.u₂ (S.n 1)) (P.V 2) P.M₂ S.F₂ g c))
    (fun b => sideVec s (L.Φ₂ *ᵥ -P.M₂ b)) (fun c => sideVec s (L.Φ₂ *ᵥ Pi.single c 1))
    (P.V 2) P.M₂ (fun h => P.x (opp s) 2 h) (fun h => sideVec s (S.base₀ (P.x s 0 h)))
    (fun h => sideVec s (S.base₁ (P.x s 1 h))) (fun h => localQ S.u₂ (S.n 1) *ᵥ P.x s 1 h)
    (fun g c => by
      rw [show P.W₂ s = mixedSlice (fun h => P.x (opp s) 2 h) (fun h => P.x s 0 h)
          (fun h => P.x s 1 h) from rfl,
        leftD_mixedSlice S.base₀ (appendLeft.comp (appendLeft.comp appendLeft)) rfl]
      simp only [map_add, map_sum, map_smul])
    (fun b => sideVec_mulVec_neg s L.Φ₂ P.M₂ b)
    (fun h => sum_smul_sideVec_mulVec s L.Φ₂ _ L.scale S.base₁ hc.2.2 _)
  have hE : ∀ h, ∑ g, P.x (opp s) 2 h g • sideVec (opp s) (S.base₂ (Pi.single g 1)) =
      sideVec (opp s) (S.base₂ (P.x (opp s) 2 h)) := fun h =>
    sum_smul_sideVec_base (opp s) S.base₂ (appendLeft.comp (appendLeft.comp appendLeft)) rfl _
  unfold Params.joint₂ Params.slices₂ Params.mixed₂
  rw [localTerms_sub, hg, ← embedSide_localTerms, embedSide_cycle, cycle_sub, cycle_smul,
    Tensor.cycle_sum]
  simp only [hE, Tensor.cycle_pure]

/-- The shared tensor `P` is the direct sum of the two scaled cores plus its six mixed blocks. -/
theorem jointCore_eq :
    P.jointCore L = embedSide 0 (L.scale • P.core 0) + embedSide 1 (L.scale • P.core 1) +
      (P.mixed₀ L 0 + P.mixed₁ L 0 + P.mixed₂ L 0) + (P.mixed₀ L 1 + P.mixed₁ L 1 + P.mixed₂ L 1) := by
  simp only [jointCore, core, mixed₀, mixed₁, mixed₂, opp_zero, opp_one, embedSide_smul,
    embedSide_sum, embedSide_pure, pure_add_left, pure_add_mid, pure_add_right,
    Finset.sum_add_distrib, smul_add]
  abel

/-- The joint decomposition. If the placement is compatible with the cores, the direct sum of the
two tensors equals the `q` terms of the shared tensor plus, for each side and each attachment,
one term for each attachment matrix. -/
theorem directSum_tensor_eq (hc : L.Compatible) :
    (P.tensor L 0).directSum (P.tensor L 1) =
      P.jointCore L + ∑ s, (P.joint₀ L s + P.joint₁ L s + P.joint₂ L s) := by
  rw [directSum_eq_embedSide, Fin.sum_univ_two, P.joint₀_eq L hc, P.joint₁_eq L hc,
    P.joint₂_eq L hc, P.joint₀_eq L hc, P.joint₁_eq L hc, P.joint₂_eq L hc, P.jointCore_eq L]
  simp only [tensor, embedSide_add]
  abel

end Params

/-! ## The upper bound -/

/-- A sum of pure tensors over a finite type has rank at most the number of terms. -/
theorem tensorRank_sum_pure_le {ι : Type*} [Fintype ι] {m n k : ℕ} (a : ι → Vec m R)
    (b : ι → Vec n R) (c : ι → Vec k R) :
    tensorRank (∑ x, Tensor.pure (a x) (b x) (c x)) ≤ Fintype.card ι := by
  have h := hasDecomposition_of_finsetSum (univ : Finset ι) a b c rfl
  rw [Finset.card_univ] at h
  exact tensorRank_le_iff.mpr h

/-- The terms of one attachment form a sum of `t + p u` pure tensors. -/
theorem tensorRank_localTerms_le {t p u dI dJ dK : ℕ} (A : Fin t → Vec dI R)
    (D : Fin p → Fin u → Vec dI R) (lB : Fin t → Vec dJ R) (lD : Fin p → Fin u → Vec dJ R)
    (rB : Fin t → Vec dK R) (rD : Fin u → Vec dK R) :
    tensorRank (localTerms A D lB lD rB rD) ≤ t + p * u := by
  refine (tensorRank_add_le _ _).trans (Nat.add_le_add ?_ ?_)
  · simpa using tensorRank_sum_pure_le A lB rB
  · rw [← Fintype.sum_prod_type']
    simpa using tensorRank_sum_pure_le (fun x : Fin p × Fin u => D x.1 x.2)
      (fun x => lD x.1 x.2) (fun x => rD x.2)

namespace Params

variable {S : Shape} (P : Params S R) (L : Placement S R)

/-- The terms of the shared tensor `P` form a sum of `q` pure tensors. -/
theorem tensorRank_jointCore_le : tensorRank (P.jointCore L) ≤ S.q := by
  unfold jointCore
  exact (tensorRank_smul_le _ _).trans ((tensorRank_sum_pure_le _ _ _).trans (by simp))

/-- The joint terms of the three attachments of one side form a sum of `H` pure tensors. -/
theorem tensorRank_joint_le (s : Fin 2) :
    tensorRank (P.joint₀ L s + P.joint₁ L s + P.joint₂ L s) ≤ S.extra := by
  refine (tensorRank_add_le _ _).trans ?_
  refine (Nat.add_le_add_right (tensorRank_add_le _ _) _).trans ?_
  simp only [joint₀, joint₁, joint₂, tensorRank_cycle, tensorRank_swap, Shape.extra]
  exact Nat.add_le_add (Nat.add_le_add (tensorRank_localTerms_le _ _ _ _ _ _)
    (tensorRank_localTerms_le _ _ _ _ _ _)) (tensorRank_localTerms_le _ _ _ _ _ _)

/-- The upper bound of the joint decomposition. If the placement is compatible with the cores,
the direct sum of the two tensors has rank at most `q + 2H`, where `H` is the number of extra
slices of one side. -/
theorem tensorRank_directSum_le (hc : L.Compatible) :
    tensorRank ((P.tensor L 0).directSum (P.tensor L 1)) ≤ S.q + 2 * S.extra := by
  rw [P.directSum_tensor_eq L hc, Fin.sum_univ_two]
  refine (tensorRank_add_le _ _).trans ?_
  refine (Nat.add_le_add (P.tensorRank_jointCore_le L) (tensorRank_add_le _ _)).trans ?_
  have h₀ := P.tensorRank_joint_le L 0
  have h₁ := P.tensorRank_joint_le L 1
  omega

end Params

end OpenTanuki.Additivity.ExplicitPair
