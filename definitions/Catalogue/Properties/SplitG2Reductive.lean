import Catalogue.Properties.Families.ExceptionalLieGroups
import Catalogue.Properties.Support.UnprovedFoundations

/-! The split form of `G₂` over every field is reductive (record O000877).

The split octonions are Zorn's vector matrices `(a, u; v, b)` in the basis
`e₁, u₁, u₂, u₃, v₁, v₂, v₃, e₂`, with identity `1 = e₁ + e₂`. Explicit automorphisms over every
field: the torus elements `(a, u; v, b) ↦ (a, Au; A⁻¹v, b)` for diagonal `A` of determinant `1`
(`torusMatrix`), the cyclic permutation of the indices of `u` and `v` (`cycleMatrix`), the swap
`(a, u; v, b) ↦ (b, -v; -u, a)` (`swapMatrix`), and the short root element `rootMatrix t`, with
`e₁ ↦ e₁ + t u₁`.

Over an algebraically closed field, a unipotent normal subgroup `H` fixes `1`; Kolchin's theorem on
the quotient by `K·1` gives a vector `w ∉ K·1` moved by `H` only within `K·1`. The vectors with this
property form a subspace `W` invariant under all automorphisms. The torus elements separate the
weight components of `w` (`restrict_mem`, `sig_ne`), and the short root element handles `w` in the
span of `e₁, e₂`, so `W` contains some `u_i` or `v_i` (`exists_single_mem`), hence all of them
(`single_mem_of_closure`). The products `u₁u₂ = v₃`, `u₂u₃ = v₁`, `v₁v₂ = -u₃`, `v₂v₃ = -u₁`,
`u₁v₁ = e₁`, `v₁u₁ = e₂` then force every point of `H` to be the identity (`eq_one_of_fix`). The
argument works in every characteristic. -/

namespace Catalogue.Properties.SplitG2Reductive

open OpenTanuki OpenTanuki.AlgebraicGroups OpenTanuki.AlgebraicGroups.MatrixAlgGroup
open Catalogue.ExceptionalLieGroups Matrix

universe u

local notation "zorn" => SplitOctonions.zornProduct

/-! ### Automorphisms of Zorn's vector matrices -/

section Automorphisms

variable {S : Type*} [Field S]

/-- The torus element `(a, u; v, b) ↦ (a, Au; A⁻¹v, b)` for `A = diag(t₁, t₂, t₃)` with
`t₁ t₂ t₃ = 1`, written with `t₃ = (t₁ t₂)⁻¹`. -/
noncomputable def torusMatrix (t₁ t₂ : S) : Matrix (Fin 8) (Fin 8) S :=
  Matrix.diagonal ![1, t₁, t₂, (t₁ * t₂)⁻¹, t₁⁻¹, t₂⁻¹, t₁ * t₂, 1]

/-- The torus element for `(t₁, t₂)` has inverse the one for `(t₁⁻¹, t₂⁻¹)`. -/
theorem torusMatrix_mul {t₁ t₂ : S} (h₁ : t₁ ≠ 0) (h₂ : t₂ ≠ 0) :
    torusMatrix t₁ t₂ * torusMatrix t₁⁻¹ t₂⁻¹ = 1 := by
  rw [torusMatrix, torusMatrix, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext k
  fin_cases k <;> simp [h₁, h₂] <;> field_simp

/-- The torus elements, the cyclic permutation, the swap, and the short root elements preserve
Zorn's product. -/
theorem torusMatrix_zorn {t₁ t₂ : S} (h₁ : t₁ ≠ 0) (h₂ : t₂ ≠ 0) (x y : Fin 8 → S) :
    torusMatrix t₁ t₂ *ᵥ zorn S x y = zorn S (torusMatrix t₁ t₂ *ᵥ x) (torusMatrix t₁ t₂ *ᵥ y) := by
  funext k
  fin_cases k <;>
    simp [torusMatrix, SplitOctonions.zornProduct, Matrix.mulVec_diagonal, dotProduct,
      cross_apply, Fin.sum_univ_three] <;> field_simp

/-- The cyclic permutation `u₁ ↦ u₂ ↦ u₃ ↦ u₁`, `v₁ ↦ v₂ ↦ v₃ ↦ v₁`. -/
def cycleMatrix (S : Type*) [Field S] : Matrix (Fin 8) (Fin 8) S :=
  permMatrix S ![0, 2, 3, 1, 5, 6, 4, 7]

theorem cycleMatrix_mul :
    cycleMatrix S * permMatrix S ![0, 3, 1, 2, 6, 4, 5, 7] = 1 := by
  rw [cycleMatrix, ExceptionalLieGroups.permMatrix_mul, ← ExceptionalLieGroups.permMatrix_id]
  congr 1
  funext k
  fin_cases k <;> rfl

theorem cycleMatrix_mul' :
    permMatrix S ![0, 3, 1, 2, 6, 4, 5, 7] * cycleMatrix S = 1 := by
  rw [cycleMatrix, ExceptionalLieGroups.permMatrix_mul, ← ExceptionalLieGroups.permMatrix_id]
  congr 1
  funext k
  fin_cases k <;> rfl

theorem cycleMatrix_zorn (x y : Fin 8 → S) :
    cycleMatrix S *ᵥ zorn S x y = zorn S (cycleMatrix S *ᵥ x) (cycleMatrix S *ᵥ y) := by
  funext k
  fin_cases k <;>
    simp [cycleMatrix, permMatrix, SplitOctonions.zornProduct, Matrix.mulVec, dotProduct,
      Fin.sum_univ_eight, cross_apply, Fin.sum_univ_three] <;> ring

/-- The swap `(a, u; v, b) ↦ (b, -v; -u, a)`. -/
def swapMatrix (S : Type*) [Field S] : Matrix (Fin 8) (Fin 8) S :=
  !![0, 0, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, -1, 0, 0, 0;
     0, 0, 0, 0, 0, -1, 0, 0;
     0, 0, 0, 0, 0, 0, -1, 0;
     0, -1, 0, 0, 0, 0, 0, 0;
     0, 0, -1, 0, 0, 0, 0, 0;
     0, 0, 0, -1, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0]

theorem swapMatrix_mul : swapMatrix S * swapMatrix S = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swapMatrix, Matrix.mul_apply, Fin.sum_univ_eight]

theorem swapMatrix_zorn (x y : Fin 8 → S) :
    swapMatrix S *ᵥ zorn S x y = zorn S (swapMatrix S *ᵥ x) (swapMatrix S *ᵥ y) := by
  funext k
  fin_cases k <;>
    simp [swapMatrix, SplitOctonions.zornProduct, Matrix.mulVec, dotProduct, Fin.sum_univ_eight,
      cross_apply, Fin.sum_univ_three] <;> ring

/-- The short root element `exp(tD)` with `D e₁ = u₁`: `e₁ ↦ e₁ + t u₁`, `u₂ ↦ u₂ + t v₃`,
`u₃ ↦ u₃ - t v₂`, `v₁ ↦ v₁ - t e₁ + t e₂ - t² u₁`, `e₂ ↦ e₂ - t u₁`. -/
def rootMatrix (t : S) : Matrix (Fin 8) (Fin 8) S :=
  !![1, 0, 0, 0, -t, 0, 0, 0;
     t, 1, 0, 0, -t ^ 2, 0, 0, -t;
     0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, -t, 0, 1, 0, 0;
     0, 0, t, 0, 0, 0, 1, 0;
     0, 0, 0, 0, t, 0, 0, 1]

theorem rootMatrix_mul (t : S) : rootMatrix t * rootMatrix (-t) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rootMatrix, Matrix.mul_apply, Fin.sum_univ_eight]
  ring

theorem rootMatrix_zorn (t : S) (x y : Fin 8 → S) :
    rootMatrix t *ᵥ zorn S x y = zorn S (rootMatrix t *ᵥ x) (rootMatrix t *ᵥ y) := by
  funext k
  fin_cases k <;>
    simp [rootMatrix, SplitOctonions.zornProduct, Matrix.mulVec, dotProduct, Fin.sum_univ_eight,
      cross_apply, Fin.sum_univ_three] <;> ring

end Automorphisms

/-! ### Products of basis vectors -/

section Products

variable {K : Type*} [Field K]

/-- The identity `e₁ + e₂` of the split octonions. -/
def one (K : Type*) [Field K] : Fin 8 → K := ![1, 0, 0, 0, 0, 0, 0, 1]

/-- The identity `e₁ + e₂` is a two-sided identity of Zorn's product. -/
theorem zorn_one_left (x : Fin 8 → K) : zorn K (one K) x = x := by
  funext k
  fin_cases k <;>
    simp [one, SplitOctonions.zornProduct, dotProduct, cross_apply, Fin.sum_univ_three]

theorem zorn_one_right (x : Fin 8 → K) : zorn K x (one K) = x := by
  funext k
  fin_cases k <;>
    simp [one, SplitOctonions.zornProduct, dotProduct, cross_apply, Fin.sum_univ_three]

/-- `(x + a·1)(y + b·1) = xy + b x + a y + ab·1`. -/
theorem zorn_add_smul_one (x y : Fin 8 → K) (a b : K) :
    zorn K (x + a • one K) (y + b • one K) =
      zorn K x y + b • x + a • y + (a * b) • one K := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, zorn_one_left,
    zorn_one_right]
  module

end Products

/-! ### Points over an algebra -/

section Points

variable (F : Type u) [Field F] {K : Type u} [Field K] [Algebra F K]

/-- The points of the split form of `G₂` over an `F`-algebra `K` are the invertible matrices
preserving Zorn's product. -/
theorem mem_points_iff (g : GL (Fin 8) K) :
    g ∈ (SplitG2.{u, u} F).points K ↔ ∀ x y : Fin 8 → K,
      (g : Matrix (Fin 8) (Fin 8) K) *ᵥ zorn K x y =
        zorn K ((g : Matrix (Fin 8) (Fin 8) K) *ᵥ x) ((g : Matrix (Fin 8) (Fin 8) K) *ᵥ y) := by
  rw [SplitG2, mem_splitG2_points]
  constructor
  · intro h x y
    have e1 := SplitOctonions.mul_eq_zornProduct (R := K) x y
    have e2 := SplitOctonions.mul_eq_zornProduct (R := K)
      (StructAlg.equivFun.symm ((g : Matrix (Fin 8) (Fin 8) K) *ᵥ x))
      (StructAlg.equivFun.symm ((g : Matrix (Fin 8) (Fin 8) K) *ᵥ y))
    have h1 := h x y
    rw [e1, e2] at h1
    exact h1
  · intro h x y
    rw [SplitOctonions.mul_eq_zornProduct, SplitOctonions.mul_eq_zornProduct]
    exact h x y

/-- An invertible matrix with inverse `N` preserving Zorn's product, as a point. -/
def toPoint (M N : Matrix (Fin 8) (Fin 8) K) (h₁ : M * N = 1) (h₂ : N * M = 1)
    (hz : ∀ x y, M *ᵥ zorn K x y = zorn K (M *ᵥ x) (M *ᵥ y)) : (SplitG2.{u, u} F).points K :=
  ⟨⟨M, N, h₁, h₂⟩, (mem_points_iff F _).mpr hz⟩

end Points

/-! ### Restriction to the eigenvalues of a diagonal automorphism -/

section Restrict

variable {K : Type*} [Field K] [DecidableEq K]

/-- Let `W` be invariant under the diagonal matrix of `d`, whose entries take the three distinct
values `a`, `b`, `c`. Then the part of each `w ∈ W` at the entries where `d = a` lies in `W`. -/
theorem restrict_mem (W : Submodule K (Fin 8 → K)) (d : Fin 8 → K) {a b c : K}
    (hab : a ≠ b) (hac : a ≠ c) (hd : ∀ j, d j = a ∨ d j = b ∨ d j = c)
    (hW : ∀ w ∈ W, Matrix.diagonal d *ᵥ w ∈ W) {w : Fin 8 → K} (hw : w ∈ W) :
    (fun j => if d j = a then w j else 0) ∈ W := by
  have hv : Matrix.diagonal d *ᵥ (Matrix.diagonal d *ᵥ w) - (b + c) • (Matrix.diagonal d *ᵥ w) +
      (b * c) • w ∈ W :=
    W.add_mem (W.sub_mem (hW _ (hW w hw)) (W.smul_mem _ (hW w hw))) (W.smul_mem _ hw)
  have he : Matrix.diagonal d *ᵥ (Matrix.diagonal d *ᵥ w) - (b + c) • (Matrix.diagonal d *ᵥ w) +
      (b * c) • w = ((a - b) * (a - c)) • (fun j => if d j = a then w j else 0) := by
    funext j
    simp only [Matrix.mulVec_diagonal, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rcases hd j with h | h | h
    · rw [ite_eq_left h, h]
      ring
    · rw [ite_eq_right (by rw [h]; exact hab.symm), h]
      ring
    · rw [ite_eq_right (by rw [h]; exact hac.symm), h]
      ring
  rw [he] at hv
  have := W.smul_mem ((a - b) * (a - c))⁻¹ hv
  rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac)),
    one_smul] at this

end Restrict

/-! ### The claim -/

section Claim

/-- The index permutations of `cycleMatrix` and `swapMatrix`. -/
def cyc : Fin 8 → Fin 8 := ![0, 2, 3, 1, 5, 6, 4, 7]

/-- The index permutation of the swap `u_i ↔ v_i`, `e₁ ↔ e₂`. -/
def sw : Fin 8 → Fin 8 := ![7, 4, 5, 6, 1, 2, 3, 0]

/-- A set of indices of `u₁, u₂, u₃, v₁, v₂, v₃` closed under `cyc` and `sw` and not empty is
all of them. -/
theorem idx_closure : ∀ I : Fin 8 → Bool, (∀ i, I i = true → I (cyc i) = true) →
    (∀ i, I i = true → I (sw i) = true) → (∃ i, i ≠ 0 ∧ i ≠ 7 ∧ I i = true) →
      ∀ j : Fin 8, j ≠ 0 → j ≠ 7 → I j = true := by
  decide +kernel

variable {K : Type*} [Field K]

/-- The cyclic permutation moves the basis vectors by `cyc`, and the swap by `sw` up to sign. -/
theorem cycleMatrix_mulVec_single (j : Fin 8) :
    cycleMatrix K *ᵥ Pi.single j 1 = Pi.single (cyc j) 1 := by
  rw [Matrix.mulVec_single_one]
  funext k
  simp [cycleMatrix, permMatrix, cyc, Pi.single_apply]

theorem swapMatrix_mulVec_single (j : Fin 8) :
    swapMatrix K *ᵥ Pi.single j 1 = Pi.single (sw j) 1 ∨
      swapMatrix K *ᵥ Pi.single j 1 = -Pi.single (sw j) 1 := by
  rw [Matrix.mulVec_single_one]
  fin_cases j
  · left; funext k; fin_cases k <;> simp [swapMatrix, sw]
  all_goals first
    | (left; funext k; fin_cases k <;> simp [swapMatrix, sw]; done)
    | (right; funext k; fin_cases k <;> simp [swapMatrix, sw])

/-- The diagonal entries of the three torus elements used to separate the basis vectors. -/
noncomputable def d₁ (t : K) : Fin 8 → K := ![1, t, t⁻¹, 1, t⁻¹, t, 1, 1]

/-- See `d₁`. -/
noncomputable def d₂ (t : K) : Fin 8 → K := ![1, 1, t, t⁻¹, 1, t⁻¹, t, 1]

/-- See `d₁`. -/
noncomputable def d₃ (t : K) : Fin 8 → K := ![1, t⁻¹, 1, t, t, 1, t⁻¹, 1]

/-- The torus elements `d₁`, `d₂`, `d₃` as torus matrices. -/
theorem torusMatrix_eq_d₁ {t : K} (ht : t ≠ 0) : torusMatrix t t⁻¹ = Matrix.diagonal (d₁ t) := by
  rw [torusMatrix, d₁]
  congr 1
  funext k
  fin_cases k <;> simp [ht]

theorem torusMatrix_eq_d₂ (t : K) : torusMatrix 1 t = Matrix.diagonal (d₂ t) := by
  rw [torusMatrix, d₂]
  congr 1
  funext k
  fin_cases k <;> simp

theorem torusMatrix_eq_d₃ (t : K) : torusMatrix t⁻¹ 1 = Matrix.diagonal (d₃ t) := by
  rw [torusMatrix, d₃]
  congr 1
  funext k
  fin_cases k <;> simp

/-- Let `t ≠ 0, ±1`. Then the three torus elements `d₁`, `d₂`, `d₃` separate each of `u₁, u₂, u₃,
v₁, v₂, v₃` from every other basis vector. -/
theorem sig_ne {t : K} (ht1 : t ≠ 1) (hti1 : t⁻¹ ≠ 1) (htti : t ≠ t⁻¹) (k : Fin 8) (hk0 : k ≠ 0)
    (hk7 : k ≠ 7) (j : Fin 8) (hjk : j ≠ k) :
    d₁ t j ≠ d₁ t k ∨ d₂ t j ≠ d₂ t k ∨ d₃ t j ≠ d₃ t k := by
  fin_cases k <;> fin_cases j <;>
    simp_all [d₁, d₂, d₃, Ne.symm ht1, Ne.symm hti1, Ne.symm htti]

/-- An invertible matrix preserving Zorn's product fixes the identity `e₁ + e₂`. -/
theorem mulVec_one {g : GL (Fin 8) K}
    (hz : ∀ x y, (g : Matrix (Fin 8) (Fin 8) K) *ᵥ zorn K x y =
      zorn K ((g : Matrix (Fin 8) (Fin 8) K) *ᵥ x) ((g : Matrix (Fin 8) (Fin 8) K) *ᵥ y)) :
    (g : Matrix (Fin 8) (Fin 8) K) *ᵥ one K = one K := by
  have h := hz (one K) (((g⁻¹ : GL (Fin 8) K) : Matrix (Fin 8) (Fin 8) K) *ᵥ one K)
  rw [zorn_one_left, Matrix.mulVec_mulVec, g.mul_inv, Matrix.one_mulVec, zorn_one_right] at h
  exact h.symm

/-- Let `h` preserve Zorn's product, let `e_i e_j = ε e_l` for basis vectors with `i, j, l`
distinct and `i, j` indices of `u` or `v`, and let `h e_m = e_m + c_m (e₁ + e₂)` for `m = i, j, l`.
Then `c_i = c_j = 0`. -/
theorem coeff_eq_zero {h : Matrix (Fin 8) (Fin 8) K}
    (hz : ∀ x y, h *ᵥ zorn K x y = zorn K (h *ᵥ x) (h *ᵥ y)) {i j l : Fin 8} {ε cᵢ cⱼ cₗ : K}
    (hzij : zorn K (Pi.single i 1) (Pi.single j 1) = ε • Pi.single l 1)
    (hi : h *ᵥ Pi.single i 1 = Pi.single i 1 + cᵢ • one K)
    (hj : h *ᵥ Pi.single j 1 = Pi.single j 1 + cⱼ • one K)
    (hl : h *ᵥ Pi.single l 1 = Pi.single l 1 + cₗ • one K)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (hi0 : one K i = 0) (hj0 : one K j = 0) :
    cᵢ = 0 ∧ cⱼ = 0 := by
  have e := hz (Pi.single i 1) (Pi.single j 1)
  rw [hzij, Matrix.mulVec_smul, hl, hi, hj, zorn_add_smul_one, hzij] at e
  have ei := congrFun e i
  have ej := congrFun e j
  simp [hij, hil, hjl, Ne.symm hij, hi0, hj0] at ei ej
  exact ⟨ej.symm, ei.symm⟩

/-- Let `W` be invariant under the torus elements, contain `e₁ + e₂`, be invariant under the
short root element `e₁ ↦ e₁ + u₁`, and contain a vector `w ∉ K·(e₁ + e₂)`. Then `W` contains one of
`u₁, u₂, u₃, v₁, v₂, v₃`. -/
theorem exists_single_mem [Infinite K] [DecidableEq K] (W : Submodule K (Fin 8 → K))
    (htor : ∀ t₁ t₂ : K, t₁ ≠ 0 → t₂ ≠ 0 → ∀ v ∈ W, torusMatrix t₁ t₂ *ᵥ v ∈ W)
    (hroot : ∀ v ∈ W, rootMatrix (1 : K) *ᵥ v ∈ W) (honeW : one K ∈ W) {w : Fin 8 → K}
    (hwW : w ∈ W) (hwL : w ∉ K ∙ one K) :
    ∃ k : Fin 8, k ≠ 0 ∧ k ≠ 7 ∧ (Pi.single k 1 : Fin 8 → K) ∈ W := by
  by_cases hA : ∃ k : Fin 8, k ≠ 0 ∧ k ≠ 7 ∧ w k ≠ 0
  · obtain ⟨k, hk0, hk7, hwk⟩ := hA
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset K)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    obtain ⟨ht0, ht1, htm⟩ := ht
    have hti1 : t⁻¹ ≠ 1 := fun h => ht1 (inv_eq_one.mp h)
    have htti : t ≠ t⁻¹ := fun h => by
      have h2 : (t - 1) * (t + 1) = 0 := by
        have : t * t = 1 := by rw [mul_eq_one_iff_eq_inv₀ ht0]; exact h
        linear_combination this
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact ht1 (sub_eq_zero.mp h3)
      · exact htm (eq_neg_of_add_eq_zero_left h3)
    have hres : ∀ d : Fin 8 → K, (∀ j, d j = 1 ∨ d j = t ∨ d j = t⁻¹) →
        (∀ v ∈ W, Matrix.diagonal d *ᵥ v ∈ W) → ∀ v ∈ W, ∀ k,
          (fun j => if d j = d k then v j else 0) ∈ W := by
      intro d hd hdW v hv k
      rcases hd k with h | h | h <;> rw [h]
      · exact restrict_mem W d (Ne.symm ht1) (Ne.symm hti1) hd hdW hv
      · exact restrict_mem W d (b := 1) (c := t⁻¹) ht1 htti
          (fun j => by rcases hd j with h | h | h <;> simp only [h, true_or, or_true]) hdW hv
      · exact restrict_mem W d (b := 1) (c := t) hti1 (Ne.symm htti)
          (fun j => by rcases hd j with h | h | h <;> simp only [h, true_or, or_true]) hdW hv
    have hd₁ : ∀ j, d₁ t j = 1 ∨ d₁ t j = t ∨ d₁ t j = t⁻¹ := fun j => by
      fin_cases j <;> simp [d₁]
    have hd₂ : ∀ j, d₂ t j = 1 ∨ d₂ t j = t ∨ d₂ t j = t⁻¹ := fun j => by
      fin_cases j <;> simp [d₂]
    have hd₃ : ∀ j, d₃ t j = 1 ∨ d₃ t j = t ∨ d₃ t j = t⁻¹ := fun j => by
      fin_cases j <;> simp [d₃]
    have hW₁ : ∀ v ∈ W, Matrix.diagonal (d₁ t) *ᵥ v ∈ W := by
      rw [← torusMatrix_eq_d₁ ht0]
      exact htor _ _ ht0 (inv_ne_zero ht0)
    have hW₂ : ∀ v ∈ W, Matrix.diagonal (d₂ t) *ᵥ v ∈ W := by
      rw [← torusMatrix_eq_d₂]
      exact htor _ _ one_ne_zero ht0
    have hW₃ : ∀ v ∈ W, Matrix.diagonal (d₃ t) *ᵥ v ∈ W := by
      rw [← torusMatrix_eq_d₃]
      exact htor _ _ (inv_ne_zero ht0) one_ne_zero
    have hsig := sig_ne ht1 hti1 htti k hk0 hk7
    have hw3 := hres _ hd₃ hW₃ _ (hres _ hd₂ hW₂ _ (hres _ hd₁ hW₁ w hwW k) k) k
    have he3 : (fun j => if d₃ t j = d₃ t k then
        (if d₂ t j = d₂ t k then (if d₁ t j = d₁ t k then w j else 0) else 0) else 0) =
          w k • (Pi.single k 1 : Fin 8 → K) := funext fun j => by
      by_cases hjk : j = k
      · subst hjk
        simp
      · rcases hsig j hjk with h | h | h <;> simp [h, hjk]
    rw [he3] at hw3
    refine ⟨k, hk0, hk7, ?_⟩
    have := W.smul_mem (w k)⁻¹ hw3
    rwa [smul_smul, inv_mul_cancel₀ hwk, one_smul] at this
  · simp only [not_exists, not_and, not_not] at hA
    have h0 : w 0 ≠ w 7 := fun h => hwL (Submodule.mem_span_singleton.mpr ⟨w 0, funext fun j => by
      fin_cases j <;> simp [one, h, hA]⟩)
    have hsub : w - w 7 • one K = (w 0 - w 7) • (Pi.single 0 1 : Fin 8 → K) :=
      funext fun j => by fin_cases j <;> simp [one, hA]
    have he : (Pi.single 0 1 : Fin 8 → K) ∈ W := by
      have := W.smul_mem (w 0 - w 7)⁻¹ (W.sub_mem hwW (W.smul_mem (w 7) honeW))
      rwa [hsub, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr h0), one_smul] at this
    have hr : rootMatrix (1 : K) *ᵥ Pi.single 0 1 = Pi.single 0 1 + Pi.single 1 1 :=
      funext fun j => by fin_cases j <;> simp [rootMatrix]
    have := hroot _ he
    rw [hr] at this
    refine ⟨1, by decide, by decide, ?_⟩
    have := W.sub_mem this he
    rwa [add_sub_cancel_left] at this

/-- Let `W` be invariant under the cyclic permutation and the swap and contain one of
`u₁, u₂, u₃, v₁, v₂, v₃`. Then it contains all of them. -/
theorem single_mem_of_closure (W : Submodule K (Fin 8 → K))
    (hcyc : ∀ v ∈ W, cycleMatrix K *ᵥ v ∈ W) (hsw : ∀ v ∈ W, swapMatrix K *ᵥ v ∈ W) {k : Fin 8}
    (hk0 : k ≠ 0) (hk7 : k ≠ 7) (hkW : (Pi.single k 1 : Fin 8 → K) ∈ W) :
    ∀ j : Fin 8, j ≠ 0 → j ≠ 7 → (Pi.single j 1 : Fin 8 → K) ∈ W := by
  classical
  have hall := idx_closure (fun j => decide ((Pi.single j 1 : Fin 8 → K) ∈ W))
    (fun j hj => by
      simp only [decide_eq_true_eq] at hj ⊢
      rw [← cycleMatrix_mulVec_single]
      exact hcyc _ hj)
    (fun j hj => by
      simp only [decide_eq_true_eq] at hj ⊢
      have := hsw _ hj
      rcases swapMatrix_mulVec_single (K := K) j with h | h
      · rwa [h] at this
      · rw [h] at this
        simpa using W.neg_mem this)
    ⟨k, hk0, hk7, by simpa using hkW⟩
  intro j hj0 hj7
  simpa using hall j hj0 hj7

/-- Products of basis vectors: `u₁u₂ = v₃`, `u₂u₃ = v₁`, `v₁v₂ = -u₃`, `v₂v₃ = -u₁`,
`u₁v₁ = e₁`, `v₁u₁ = e₂`. -/
theorem z12 : zorn K (Pi.single 1 1) (Pi.single 2 1) = (1 : K) • Pi.single 6 1 := by
  funext j; fin_cases j <;>
    simp [SplitOctonions.zornProduct, cross_apply, dotProduct, Fin.sum_univ_three]

theorem z23 : zorn K (Pi.single 2 1) (Pi.single 3 1) = (1 : K) • Pi.single 4 1 := by
  funext j; fin_cases j <;>
    simp [SplitOctonions.zornProduct, cross_apply, dotProduct, Fin.sum_univ_three]

theorem z45 : zorn K (Pi.single 4 1) (Pi.single 5 1) = (-1 : K) • Pi.single 3 1 := by
  funext j; fin_cases j <;>
    simp [SplitOctonions.zornProduct, cross_apply, dotProduct, Fin.sum_univ_three]

theorem z56 : zorn K (Pi.single 5 1) (Pi.single 6 1) = (-1 : K) • Pi.single 1 1 := by
  funext j; fin_cases j <;>
    simp [SplitOctonions.zornProduct, cross_apply, dotProduct, Fin.sum_univ_three]

theorem z14 : zorn K (Pi.single 1 1) (Pi.single 4 1) = Pi.single 0 1 := by
  funext j; fin_cases j <;>
    simp [SplitOctonions.zornProduct, cross_apply, dotProduct, Fin.sum_univ_three]

theorem z41 : zorn K (Pi.single 4 1) (Pi.single 1 1) = Pi.single 7 1 := by
  funext j; fin_cases j <;>
    simp [SplitOctonions.zornProduct, cross_apply, dotProduct, Fin.sum_univ_three]

/-- Let `h` preserve Zorn's product and move each of `u₁, u₂, u₃, v₁, v₂, v₃` by a multiple of the
identity `e₁ + e₂`. Then `h = 1`. -/
theorem eq_one_of_fix {h : Matrix (Fin 8) (Fin 8) K}
    (hz : ∀ x y, h *ᵥ zorn K x y = zorn K (h *ᵥ x) (h *ᵥ y))
    (hc : ∀ j : Fin 8, j ≠ 0 → j ≠ 7 → ∃ c : K, h *ᵥ Pi.single j 1 = Pi.single j 1 + c • one K) :
    h = 1 := by
  obtain ⟨c₁, h₁⟩ := hc 1 (by decide) (by decide)
  obtain ⟨c₂, h₂⟩ := hc 2 (by decide) (by decide)
  obtain ⟨c₃, h₃⟩ := hc 3 (by decide) (by decide)
  obtain ⟨c₄, h₄⟩ := hc 4 (by decide) (by decide)
  obtain ⟨c₅, h₅⟩ := hc 5 (by decide) (by decide)
  obtain ⟨c₆, h₆⟩ := hc 6 (by decide) (by decide)
  obtain ⟨hc₁, hc₂⟩ := coeff_eq_zero hz z12 h₁ h₂ h₆ (by decide) (by decide) (by decide)
    (by simp [one]) (by simp [one])
  obtain ⟨-, hc₃⟩ := coeff_eq_zero hz z23 h₂ h₃ h₄ (by decide) (by decide) (by decide)
    (by simp [one]) (by simp [one])
  obtain ⟨hc₄, hc₅⟩ := coeff_eq_zero hz z45 h₄ h₅ h₃ (by decide) (by decide) (by decide)
    (by simp [one]) (by simp [one])
  obtain ⟨-, hc₆⟩ := coeff_eq_zero hz z56 h₅ h₆ h₁ (by decide) (by decide) (by decide)
    (by simp [one]) (by simp [one])
  rw [hc₁, zero_smul, add_zero] at h₁
  rw [hc₂, zero_smul, add_zero] at h₂
  rw [hc₃, zero_smul, add_zero] at h₃
  rw [hc₄, zero_smul, add_zero] at h₄
  rw [hc₅, zero_smul, add_zero] at h₅
  rw [hc₆, zero_smul, add_zero] at h₆
  have h₀ : h *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
    rw [← z14, hz, h₁, h₄]
  have h₇ : h *ᵥ Pi.single 7 1 = Pi.single 7 1 := by
    rw [← z41, hz, h₁, h₄]
  have hfix : ∀ j : Fin 8, h *ᵥ Pi.single j 1 = Pi.single j 1 := by
    intro j
    fin_cases j
    exacts [h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇]
  ext i j
  have := congrFun (hfix j) i
  rw [Matrix.mulVec_single_one] at this
  simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using this

/-- Let `F` be a field. Then the split form of `G₂` over `F`, the automorphism group of the split
octonions, is reductive. Over an algebraically closed field `K ⊇ F`, a unipotent normal subgroup
`H` fixes the identity `1 = e₁ + e₂`, so by Kolchin's theorem on the quotient by `K·1` there is a
vector `w ∉ K·1` with `hw - w ∈ K·1` for all `h ∈ H`. The vectors with this property form a
subspace invariant under all automorphisms; the torus elements separate its weight components,
the short root element `e₁ ↦ e₁ + u₁` and the Weyl elements then put all of `u₁, u₂, u₃, v₁, v₂, v₃`
into it, and the products `u₁u₂ = v₃`, `u₂u₃ = v₁`, `v₁v₂ = -u₃`, `v₂v₃ = -u₁`, `u₁v₁ = e₁`,
`v₁u₁ = e₂` force every `h ∈ H` to fix the whole basis. -/
theorem isReductiveAlgGroup (F : Type u) [Field F] : IsReductiveAlgGroup (SplitG2.{u, u} F) := by
  intro K _ _ _ H hN _ _ hU
  classical
  have hG : ∀ g ∈ (SplitG2.{u, u} F).points K,
      g ∈ ((SplitG2.{u, u} F).baseChange K).points K := fun g hg =>
    (MatrixAlgGroup.mem_points_baseChange _ K g).mpr hg
  have hT : ∀ h ∈ H.points K, ∀ x y : Fin 8 → K,
      (h : Matrix (Fin 8) (Fin 8) K) *ᵥ zorn K x y =
        zorn K ((h : Matrix (Fin 8) (Fin 8) K) *ᵥ x) ((h : Matrix (Fin 8) (Fin 8) K) *ᵥ y) :=
    fun h hh => (mem_points_iff F h).mp
      ((MatrixAlgGroup.mem_points_baseChange _ K h).mp ((hN K).1 hh))
  have hone : ∀ h ∈ H.points K, (h : Matrix (Fin 8) (Fin 8) K) *ᵥ one K = one K :=
    fun h hh => mulVec_one (hT h hh)
  set L : Submodule K (Fin 8 → K) := K ∙ one K
  have hgL : ∀ g ∈ (SplitG2.{u, u} F).points K, ∀ x ∈ L, (g : Matrix (Fin 8) (Fin 8) K) *ᵥ x ∈ L :=
    fun g hg x hx => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [Matrix.mulVec_smul, mulVec_one ((mem_points_iff F g).mp hg)]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  -- the vectors moved by `H` only within `K·1`
  let W : Submodule K (Fin 8 → K) :=
    { carrier := {x | ∀ h ∈ H.points K, (h : Matrix (Fin 8) (Fin 8) K) *ᵥ x - x ∈ L}
      add_mem' := fun {a b} ha hb h hh => by
        rw [Matrix.mulVec_add, add_sub_add_comm]
        exact L.add_mem (ha h hh) (hb h hh)
      zero_mem' := fun h _ => by simp
      smul_mem' := fun c v hv h hh => by
        rw [Matrix.mulVec_smul, ← smul_sub]
        exact L.smul_mem c (hv h hh) }
  have hWinv : ∀ g ∈ (SplitG2.{u, u} F).points K, ∀ w ∈ W,
      (g : Matrix (Fin 8) (Fin 8) K) *ᵥ w ∈ W := by
    intro g hg w hw h hh
    have hc : g⁻¹ * h * g⁻¹⁻¹ ∈ H.points K :=
      (hN K).2 g⁻¹ (hG _ ((SplitG2.{u, u} F).points K |>.inv_mem hg)) h hh
    rw [inv_inv] at hc
    have e : (h : Matrix (Fin 8) (Fin 8) K) *ᵥ ((g : Matrix (Fin 8) (Fin 8) K) *ᵥ w) -
        (g : Matrix (Fin 8) (Fin 8) K) *ᵥ w = (g : Matrix (Fin 8) (Fin 8) K) *ᵥ
          (((g⁻¹ * h * g : GL (Fin 8) K) : Matrix (Fin 8) (Fin 8) K) *ᵥ w - w) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul,
        ← Units.val_mul, show g * (g⁻¹ * h * g) = h * g by group]
    rw [e]
    exact hgL g hg _ (hw _ hc)
  have honeW : one K ∈ W := fun h hh => by rw [hone h hh, sub_self]; exact L.zero_mem
  -- Kolchin's theorem on the quotient by `K·1`
  have hLinv : ∀ h ∈ H.points K, L ≤ L.comap (Matrix.toLin' (h : Matrix (Fin 8) (Fin 8) K)) :=
    fun h hh x hx => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [Submodule.mem_comap, Matrix.toLin'_apply, Matrix.mulVec_smul, hone h hh]
      exact L.smul_mem c (Submodule.mem_span_singleton_self _)
  have hsingle1 : (Pi.single 1 1 : Fin 8 → K) ∉ L := fun hx => by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
    have := congrFun hc 1
    simp [one] at this
  have : Nontrivial ((Fin 8 → K) ⧸ L) :=
    ⟨⟨L.mkQ (Pi.single 1 1), 0, fun h => hsingle1 ((Submodule.Quotient.mk_eq_zero L).mp h)⟩⟩
  let Sset : Set (Module.End K ((Fin 8 → K) ⧸ L)) :=
    {f | ∃ (h : GL (Fin 8) K) (hh : h ∈ H.points K),
      f = L.mapQ L (Matrix.toLin' (h : Matrix (Fin 8) (Fin 8) K)) (hLinv h hh)}
  have hpowQ : ∀ (h : GL (Fin 8) K) (hh : h ∈ H.points K) (m : ℕ) (x : Fin 8 → K),
      ((L.mapQ L (Matrix.toLin' (h : Matrix (Fin 8) (Fin 8) K)) (hLinv h hh) - 1) ^ m)
        (L.mkQ x) = L.mkQ ((((h : Matrix (Fin 8) (Fin 8) K) - 1) ^ m) *ᵥ x) := by
    intro h hh m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ', ← Matrix.mulVec_mulVec]
      simp [Submodule.mapQ_apply, Matrix.toLin'_apply]
      rw [← Submodule.Quotient.mk_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mulVec]
  obtain ⟨q, hq0, hqfix⟩ := exists_fixed_of_isNilpotent_sub_one Sset
    (by
      rintro _ ⟨h, hh, rfl⟩
      obtain ⟨m, hm⟩ := hU K h hh
      refine ⟨m, Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)⟩
      rw [LinearMap.comp_apply, hpowQ h hh m x, hm]
      simp)
    (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      refine ⟨a * b, (H.points K).mul_mem ha hb, Submodule.linearMap_qext _ (LinearMap.ext
        fun x => ?_)⟩
      simp [Submodule.mapQ_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec])
  obtain ⟨w, rfl⟩ := L.mkQ_surjective q
  have hwL : w ∉ L := fun hw => hq0 ((Submodule.Quotient.mk_eq_zero L).mpr hw)
  have hwW : w ∈ W := fun h hh => by
    have := hqfix _ ⟨h, hh, rfl⟩
    rw [Submodule.mkQ_apply, Submodule.mapQ_apply, Matrix.toLin'_apply] at this
    exact (Submodule.Quotient.eq L).mp this
  -- invariance under explicit automorphisms
  have hpt : ∀ (M N : Matrix (Fin 8) (Fin 8) K) (h₁ : M * N = 1) (h₂ : N * M = 1)
      (_ : ∀ x y, M *ᵥ zorn K x y = zorn K (M *ᵥ x) (M *ᵥ y)), ∀ v ∈ W, M *ᵥ v ∈ W :=
    fun M N h₁ h₂ hz v hv =>
      hWinv (toPoint F M N h₁ h₂ hz).val (toPoint F M N h₁ h₂ hz).property v hv
  have htor : ∀ t₁ t₂ : K, t₁ ≠ 0 → t₂ ≠ 0 → ∀ v ∈ W, torusMatrix t₁ t₂ *ᵥ v ∈ W :=
    fun t₁ t₂ h₁ h₂ => hpt _ (torusMatrix t₁⁻¹ t₂⁻¹) (torusMatrix_mul h₁ h₂)
      (by simpa using torusMatrix_mul (inv_ne_zero h₁) (inv_ne_zero h₂)) (torusMatrix_zorn h₁ h₂)
  obtain ⟨k, hk0, hk7, hkW⟩ := exists_single_mem W htor
    (hpt _ (rootMatrix (-1)) (rootMatrix_mul 1) (by simpa using rootMatrix_mul (-1 : K))
      (rootMatrix_zorn 1)) honeW hwW hwL
  have hallW := single_mem_of_closure W (hpt _ _ cycleMatrix_mul cycleMatrix_mul' cycleMatrix_zorn)
    (hpt _ _ swapMatrix_mul swapMatrix_mul swapMatrix_zorn) hk0 hk7 hkW
  refine eq_bot_iff.mpr fun h hh => Subgroup.mem_bot.mpr (Units.ext ?_)
  refine eq_one_of_fix (hT h hh) fun j hj0 hj7 => ?_
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hallW j hj0 hj7 h hh)
  exact ⟨c, by rw [hc, add_sub_cancel]⟩

end Claim

end Catalogue.Properties.SplitG2Reductive
