import OpenTanuki.Additivity.ExplicitPair.Identity
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Nat.Factorial.SuperFactorial

/-!
# The explicit pair: the specific parameters and the upper bound

This module fixes the sizes and the integer parameters of the explicit pair and proves that the
direct sum of the two integer tensors has rank at most `4111` over every commutative ring, in
particular over `ℚ`, `ℝ` and `ℂ`.

The sizes are `q = 53`, base widths `(n₀, n₁, n₂) = (12, 12, 13)`, first auxiliary widths
`(t₀, t₁, t₂) = (107, 107, 126)` and local right widths `(u₀, u₁, u₂) = (46, 46, 45)`. Each summand
then has format `831 × 738 × 938` and `H = 659 + 659 + 711 = 2029` extra slices, and the joint
decomposition has `q + 2H = 4111` terms.

The coordinate change of a local right space sends `y` to `(Q₀⁻¹ y_head, y_tail - Q_tail Q₀⁻¹ y_head)`,
where `Q₀` is the Vandermonde matrix with nodes `1, …, 12` formed by the first `12` rows of `Q`.
Multiplied by `det Q₀`, it becomes the integral map
`y ↦ (adj Q₀ y_head, det Q₀ · y_tail - Q_tail adj Q₀ y_head)`, which sends `Q v` to `det Q₀ · v`.
For a general shape the right modes 0 and 1 may have different base widths, so the integral
placement scales the core by the product `d₀ d₁` of the two determinants and multiplies each
coordinate change by the determinant of the other mode. With this placement every factor of every
term is an integer, and the tensors are `d₀ d₁` times the rational construction. For the explicit
pair `d₀ = d₁ = ∏_{j ≤ 11} j!`. The integer tensors `T_0` and `T_1` of the explicit pair multiply
every factor of the rational construction by `D_* = ∏_{j ≤ 12} j!` instead, so they are `D_*³`
times the rational tensors and `12!² · D_*` times the integral tensors.

The core factors, the signature nodes and the matrices `M` are iterated exponentials such as
`B^{E^a}`. They are defined here as natural-number expressions and are never evaluated.
-/

namespace OpenTanuki.Additivity.ExplicitPair

open Finset Matrix

variable {R : Type*} [CommRing R]

/-! ## The integral coordinate change -/

/-- The first `n` rows of `Q`: the Vandermonde matrix with nodes `1, …, n`. -/
def headQ (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.vandermonde fun d : Fin n => ((d : ℕ) + 1 : R)

/-- The last `r` rows of `Q`, with rows indexed by `e < r` and nodes `n + e + 1`. -/
def tailQ (n r : ℕ) : Matrix (Fin r) (Fin n) R :=
  Matrix.of fun e d => (((n + e : ℕ) : R) + 1) ^ (d : ℕ)

/-- The coordinate change of a local right space of dimension `n + r`, multiplied by `det Q₀`:
`y ↦ base (adj Q₀ y_head) + slot (det Q₀ · y_tail - Q_tail adj Q₀ y_head)`. Here `base` places the
base of the right mode and `slot` places the right auxiliary space. -/
def adjChange {n r e : ℕ} (base : Vec n R →ₗ[R] Vec e R) (slot : Vec r R →ₗ[R] Vec e R) :
    Vec (n + r) R →ₗ[R] Vec e R :=
  base ∘ₗ (headQ n : Matrix (Fin n) (Fin n) R).adjugate.mulVecLin ∘ₗ
      LinearMap.funLeft R R (Fin.castAdd r) +
    slot ∘ₗ ((headQ n : Matrix (Fin n) (Fin n) R).det • LinearMap.funLeft R R (Fin.natAdd n) -
      (tailQ n r : Matrix (Fin r) (Fin n) R).mulVecLin ∘ₗ
        (headQ n : Matrix (Fin n) (Fin n) R).adjugate.mulVecLin ∘ₗ
          LinearMap.funLeft R R (Fin.castAdd r))

/-- The integral coordinate change sends the image `Q v` of a base vector `v` to `det Q₀` times
`v` in the base. -/
theorem adjChange_localQ {n r e : ℕ} (base : Vec n R →ₗ[R] Vec e R) (slot : Vec r R →ₗ[R] Vec e R)
    (v : Vec n R) :
    adjChange base slot (localQ (n + r) n *ᵥ v) = (headQ n : Matrix (Fin n) (Fin n) R).det • base v := by
  have hh : LinearMap.funLeft R R (Fin.castAdd r) (localQ (n + r) n *ᵥ v) = headQ n *ᵥ v := by
    funext d
    simp [LinearMap.funLeft_apply, Matrix.mulVec, dotProduct, localQ, headQ,
      Matrix.vandermonde_apply]
  have ht : LinearMap.funLeft R R (Fin.natAdd n) (localQ (n + r) n *ᵥ v) = tailQ n r *ᵥ v := by
    funext d
    simp [LinearMap.funLeft_apply, Matrix.mulVec, dotProduct, localQ, tailQ]
  have hadj : (headQ n).adjugate *ᵥ (headQ n *ᵥ v) = (headQ n : Matrix (Fin n) (Fin n) R).det • v := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [adjChange, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, Matrix.mulVecLin_apply, hh, ht, hadj, sub_self,
    map_zero, add_zero, map_smul]

/-- The determinant of the Vandermonde matrix with nodes `1, …, n + 1` is the superfactorial
`∏_{j ≤ n} j!`. -/
theorem headQ_det (n : ℕ) :
    (headQ (n + 1) : Matrix (Fin (n + 1)) (Fin (n + 1)) R).det = Nat.superFactorial n := by
  rw [headQ, Matrix.det_vandermonde_add (fun d : Fin (n + 1) => ((d : ℕ) : R)) 1]
  exact Matrix.det_vandermonde_id_eq_superFactorial n

namespace Shape

variable (S : Shape)

/-- The integral placement of a shape. Write `d₀` and `d₁` for the determinants of the
Vandermonde matrices with nodes `1, …, n₀` and `1, …, n₁`. The core is scaled by `d₀ d₁`, and each
local right space is placed by the integral coordinate change of its right mode, multiplied by
the determinant of the other mode. -/
def adjPlacement (R : Type*) [CommRing R] : Placement S R where
  scale := (headQ (S.n 0) : Matrix (Fin (S.n 0)) (Fin (S.n 0)) R).det *
    (headQ (S.n 1) : Matrix (Fin (S.n 1)) (Fin (S.n 1)) R).det
  Φ₀ := LinearMap.toMatrix' ((headQ (S.n 0) : Matrix (Fin (S.n 0)) (Fin (S.n 0)) R).det •
    adjChange (n := S.n 1) (r := S.r 0) (appendLeft.comp (appendLeft.comp appendLeft))
      (appendRight.comp appendLeft))
  Φ₁ := LinearMap.toMatrix' ((headQ (S.n 1) : Matrix (Fin (S.n 1)) (Fin (S.n 1)) R).det •
    adjChange (n := S.n 0) (r := S.r 1) (appendLeft.comp (appendLeft.comp appendLeft))
      appendRight)
  Φ₂ := LinearMap.toMatrix' ((headQ (S.n 0) : Matrix (Fin (S.n 0)) (Fin (S.n 0)) R).det •
    adjChange (n := S.n 1) (r := S.r 2) (appendLeft.comp (appendLeft.comp appendLeft))
      (appendRight.comp appendRight))

/-- The integral placement is compatible with the cores, for every shape. -/
theorem adjPlacement_compatible (R : Type*) [CommRing R] : (S.adjPlacement R).Compatible := by
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_⟩
  · simp only [adjPlacement, LinearMap.toMatrix'_mulVec, LinearMap.smul_apply, adjChange_localQ,
      smul_smul, LinearMap.comp_apply, base₁_eq]
  · simp only [adjPlacement, LinearMap.toMatrix'_mulVec, LinearMap.smul_apply, adjChange_localQ,
      smul_smul, LinearMap.comp_apply, base₀_eq, mul_comm]
  · simp only [adjPlacement, LinearMap.toMatrix'_mulVec, LinearMap.smul_apply, adjChange_localQ,
      smul_smul, LinearMap.comp_apply, base₁_eq]

end Shape

/-! ## The sizes -/

/-- The sizes of the explicit pair: `q = 53`, `n = (12, 12, 13)`, `t = (107, 107, 126)` and right
auxiliary widths `r = (34, 34, 33)`, so that the local right widths are `u = (46, 46, 45)`. -/
def explicitShape : Shape where
  q := 53
  n := ![12, 12, 13]
  t := ![107, 107, 126]
  r := ![34, 34, 33]

/-- The local right widths are `46`, `46` and `45`. -/
theorem explicitShape_u : explicitShape.u₀ = 46 ∧ explicitShape.u₁ = 46 ∧ explicitShape.u₂ = 45 :=
  ⟨rfl, rfl, rfl⟩

/-- The attachments have `t + p u = 659`, `659` and `711` slice labels. -/
theorem explicitShape_labels :
    explicitShape.labels₀ = 659 ∧ explicitShape.labels₁ = 659 ∧ explicitShape.labels₂ = 711 :=
  ⟨rfl, rfl, rfl⟩

/-- Each side has `H = 659 + 659 + 711 = 2029` extra slices. -/
theorem explicitShape_extra : explicitShape.extra = 2029 := rfl

/-- Each summand has format `831 × 738 × 938`. -/
theorem explicitShape_dims :
    explicitShape.dim₀ = 831 ∧ explicitShape.dim₁ = 738 ∧ explicitShape.dim₂ = 938 :=
  ⟨rfl, rfl, rfl⟩

/-- The joint decomposition has `q + 2H = 4111` terms. -/
theorem explicitShape_count : explicitShape.q + 2 * explicitShape.extra = 4111 := rfl

/-! ## The integer parameters

The parameters come from the substitution `z_a ↦ B^{E^a}` of the specialization lemma, with
`J = 2^{4^v}`, `E = δ J + 1` and `B = 2 (J H)^J + 1`, for a number `v` of unknowns, a degree `δ`
and a coefficient bound `H`. -/

namespace Explicit

/-- The exponent bound `J = 2^{4^v}` of the specialization lemma. -/
def radixJ (v : ℕ) : ℕ := 2 ^ (4 ^ v)

/-- The radix exponent `E = δ J + 1` of the specialization lemma. -/
def radixE (δ v : ℕ) : ℕ := δ * radixJ v + 1

/-- The radix base `B = 2 (J H)^J + 1` of the specialization lemma. -/
def radixB (v H : ℕ) : ℕ := 2 * (radixJ v * H) ^ radixJ v + 1

/-- The coefficient bound `H_c = 100 q (1 + 46)^13` for the cores, where `46` is the largest local
right width. -/
def coreHeight : ℕ := 100 * 53 * (1 + 46) ^ 13

/-- The radix exponent `E_c` of the cores, with `δ_c = 3` and `v_c = 2000`. -/
def coreE : ℕ := radixE 3 2000

/-- The radix base `B_c` of the cores. -/
def coreB : ℕ := radixB 2000 coreHeight

/-- The offset `∑_{l < i} n_l` of mode `i`. -/
def modeOffset (i : Fin 3) : ℕ := ∑ l ∈ univ.filter (· < i), explicitShape.n l

/-- The index `a(i, s, d, h) = q (2 ∑_{l < i} n_l + s n_i + d) + h` of the core entry
`(x s i h)_d`. -/
def coreIndex (i : Fin 3) (s : Fin 2) (d h : ℕ) : ℕ :=
  53 * (2 * modeOffset i + (s : ℕ) * explicitShape.n i + d) + h

/-- The largest core entry `A_max = B_c^{E_c^{2 q ∑ n_i - 1}}`. -/
def coreMax : ℕ := coreB ^ (coreE ^ (2 * 53 * (12 + 12 + 13) - 1))

/-- The local right widths `u_i`. -/
def width : Fin 3 → ℕ := ![46, 46, 45]

/-- The widths `u_i` are the local right widths of the shape of the explicit pair. -/
theorem width_eq : width 0 = explicitShape.u₀ ∧ width 1 = explicitShape.u₁ ∧
    width 2 = explicitShape.u₂ :=
  ⟨rfl, rfl, rfl⟩

/-- The radix exponent `E_sig = p u + 1` of the signature of attachment `i`. -/
def sigE (i : Fin 3) : ℕ := explicitShape.n i * width i + 1

/-- The radix base `B_sig = 2 (p u)! + 1` of the signature of attachment `i`. -/
def sigB (i : Fin 3) : ℕ := 2 * (explicitShape.n i * width i).factorial + 1

/-- The signature node `ζ_b = B_sig^{E_sig^b}` of attachment `i`. -/
def sigNode (i : Fin 3) (b : ℕ) : ℕ := sigB i ^ (sigE i ^ b)

/-- The largest signature entry `V_max = ζ_{t-1}^{p-1}` of attachment `i`. -/
def sigMax (i : Fin 3) : ℕ := sigNode i (explicitShape.t i - 1) ^ (explicitShape.n i - 1)

/-- The coefficient bound `H_g = 100 q · 13 (1 + u)^13 (1 + A_max)^3 (1 + V_max)` of
attachment `i`. -/
def graphHeight (i : Fin 3) : ℕ :=
  100 * 53 * 13 * (1 + width i) ^ 13 * (1 + coreMax) ^ 3 * (1 + sigMax i)

/-- The radix exponent `E_g` of the matrices `M`, with `δ_g = 1` and `v_g = 100000`. -/
def graphE : ℕ := radixE 1 100000

/-- The radix base `B_g` of the matrix `M` of attachment `i`. -/
def graphB (i : Fin 3) : ℕ := radixB 100000 (graphHeight i)

/-- The entry `M_bc = B_g^{E_g^{b u + c}}` of the matrix `M` of attachment `i`. -/
def graphEntry (i : Fin 3) (b c : ℕ) : ℕ := graphB i ^ (graphE ^ (b * width i + c))

/-- The normalizing factor `D_* = ∏_{j ≤ 12} j!`, by which the integer tensors multiply every factor
of the rational construction. -/
def normalizer : ℕ := Nat.superFactorial 12

end Explicit

/-- The integer parameters of the explicit pair: the core entries
`(x s i h)_d = B_c^{E_c^{a(i, s, d, h)}}`, the signatures `V b g = ζ_b^g` and the matrices
`M b c = B_g^{E_g^{b u + c}}`. -/
def explicitParams : Params explicitShape ℤ where
  x s i h d := (Explicit.coreB : ℤ) ^ (Explicit.coreE ^ Explicit.coreIndex i s d h)
  V i b g := (Explicit.sigNode i b : ℤ) ^ (g : ℕ)
  M₀ b c := Explicit.graphEntry 0 b c
  M₁ b c := Explicit.graphEntry 1 b c
  M₂ b c := Explicit.graphEntry 2 b c

/-- The placement of the explicit pair: the integral placement of its shape. Its scale is
`(∏_{j ≤ 11} j!)²`. -/
abbrev explicitPlacement (R : Type*) [CommRing R] : Placement explicitShape R :=
  explicitShape.adjPlacement R

/-- The scale of the cores of the explicit pair is `(∏_{j ≤ 11} j!)²`. -/
theorem explicitPlacement_scale (R : Type*) [CommRing R] :
    (explicitPlacement R).scale = (Nat.superFactorial 11 : R) ^ 2 := by
  simp only [explicitPlacement, Shape.adjPlacement]
  change (headQ (11 + 1) : Matrix (Fin (11 + 1)) (Fin (11 + 1)) R).det *
    (headQ (11 + 1) : Matrix (Fin (11 + 1)) (Fin (11 + 1)) R).det = _
  rw [headQ_det, sq]

/-- The two integer tensors `T_0` and `T_1` of the explicit pair, for `s = 0` and `s = 1`, of format
`831 × 738 × 938`. They are the rational construction with every factor of every term multiplied by
`D_* = ∏_{j ≤ 12} j!`. Since the integral placement scales the rational construction by
`(∏_{j ≤ 11} j!)²`, these tensors are `12!² · D_*` times the integral tensors. -/
def explicitTensor (s : Fin 2) : Tensor 831 738 938 ℤ :=
  ((Nat.factorial 12 ^ 2 * Explicit.normalizer : ℕ) : ℤ) •
    explicitParams.tensor (explicitPlacement ℤ) s

/-! ## The upper bound -/

/-- Scaling both summands by the same scalar scales their direct sum. -/
theorem directSum_smul {m n k : ℕ} (c : R) (T T' : Tensor m n k R) :
    (c • T).directSum (c • T') = c • T.directSum T' := by
  funext i j o
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    induction o using Fin.addCases <;> simp [Tensor.directSum, -Fin.natAdd_eq_addNat]

/-- Over the integers, the direct sum of the two tensors has rank at most `4111`. -/
theorem explicitTensor_tensorRank_directSum_le_int :
    tensorRank ((explicitTensor 0).directSum (explicitTensor 1)) ≤ 4111 := by
  have h := (tensorRank_smul_le ((Nat.factorial 12 ^ 2 * Explicit.normalizer : ℕ) : ℤ)
    ((explicitParams.tensor (explicitPlacement ℤ) 0).directSum
      (explicitParams.tensor (explicitPlacement ℤ) 1))).trans
    ((explicitParams.tensorRank_directSum_le (explicitPlacement ℤ)
      (explicitShape.adjPlacement_compatible ℤ)).trans explicitShape_count.le)
  rw [← directSum_smul] at h
  exact h

/-- The upper bound of the main theorem. Let `K` be a commutative ring, for instance `ℚ`, `ℝ` or
`ℂ`, and view the two integer tensors over `K`. Then their direct sum has rank at most `4111`
over `K`. -/
theorem explicitTensor_tensorRank_directSum_le (K : Type*) [CommRing K] :
    tensorRank (fun i j o =>
        Int.castRingHom K ((explicitTensor 0).directSum (explicitTensor 1) i j o)) ≤ 4111 :=
  (tensorRank_map_le _ _).trans explicitTensor_tensorRank_directSum_le_int

end OpenTanuki.Additivity.ExplicitPair
