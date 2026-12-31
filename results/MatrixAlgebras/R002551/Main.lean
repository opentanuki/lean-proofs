import Catalogue.Maps.ToeplitzTimesDenseMatrixMultiplication
import Catalogue.RankHelpers.FiniteInstances
import Catalogue.RankHelpers.MoreInstances
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Rat.Floor
import OpenTanuki.Bilinear.Quantities

import OpenTanuki.Border.Flattening
import OpenTanuki.Border.Transform

/-! A degree-one Koszul flattening with a unit. Restrict the first factor to the identity, the
Toeplitz shift `J^k` and its transpose, `k := ⌊n/2⌋`. The commutator of left multiplication by
`J^k` and by `(Jᵀ)^k` is `diag(1, …, 1, 0, …, 0, -1, …, -1)` with `k` entries `1` and `k` entries
`-1`, acting on each of the `p` columns, so it has rank `2kp`; the border rank, and with it the rank, is at least
`(2np + 2kp)/2 = np + p⌊n/2⌋`. -/

namespace MatrixAlgebras.R002551
open OpenTanuki Matrix

section Koszul

variable {F : Type} [Field F] {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The rows of the Koszul flattening used by the certificate: `r` selected rows of the first
block and all rows of the other two. -/
def rowsS (ρ : ι → Fin d) : ι ⊕ (Fin d ⊕ Fin d) → Fin 3 × Fin d :=
  Sum.elim (fun a => (0, ρ a)) (Sum.elim (fun y => (1, y)) (fun y => (2, y)))

/-- The columns: all columns of the pairs `(0, 1)` and `(0, 2)`, and `r` selected columns of the
pair `(1, 2)`. -/
def colsS (σ : ι → Fin d) : Fin d ⊕ (Fin d ⊕ ι) → (Fin 3 × Fin 3) × Fin d :=
  Sum.elim (fun z => ((0, 1), z)) (Sum.elim (fun z => ((0, 2), z)) (fun a => ((1, 2), σ a)))

/-- The scaled inverse of the selected Koszul block. -/
def BS (N : Fin 3 → Matrix (Fin d) (Fin d) F) (ρ σ : ι → Fin d) (W : Matrix ι ι F) :
    Matrix (Fin d ⊕ (Fin d ⊕ ι)) (ι ⊕ (Fin d ⊕ Fin d)) F :=
  let N1R := (N 1).submatrix ρ id
  let N2R := (N 2).submatrix ρ id
  let N1S := (N 1).submatrix id σ
  let N2S := (N 2).submatrix id σ
  fun i j => match i, j with
  | .inl u, .inl f => (N2S * W) u f
  | .inl u, .inr (.inl g) => (N2S * W * N1R - 1 : Matrix (Fin d) (Fin d) F) u g
  | .inl u, .inr (.inr h) => (N2S * W * N2R) u h
  | .inr (.inl v), .inl f => (-(N1S * W)) v f
  | .inr (.inl v), .inr (.inl g) => (-(N1S * W * N1R)) v g
  | .inr (.inl v), .inr (.inr h) => (-(N1S * W * N2R) - 1 : Matrix (Fin d) (Fin d) F) v h
  | .inr (.inr w), .inl f => W w f
  | .inr (.inr w), .inr (.inl g) => (W * N1R) w g
  | .inr (.inr w), .inr (.inr h) => (W * N2R) w h

theorem KS_mul_BS (N : Fin 3 → Matrix (Fin d) (Fin d) F) (h0 : N 0 = 1) (ρ σ : ι → Fin d)
    (W : Matrix ι ι F) (hW : (N 1 * N 2 - N 2 * N 1).submatrix ρ σ * W = 1) :
    (Tensor.koszulFirst (fun u y z => N u y z : Tensor 3 d d F)).submatrix (rowsS ρ) (colsS σ) *
      BS N ρ σ W = 1 := by
  set N1R := (N 1).submatrix ρ id
  set N2R := (N 2).submatrix ρ id
  set N1S := (N 1).submatrix id σ
  set N2S := (N 2).submatrix id σ
  have hC : N1R * N2S - N2R * N1S = (N 1 * N 2 - N 2 * N 1).submatrix ρ σ := by
    ext a b
    simp [N1R, N2R, N1S, N2S, Matrix.mul_apply]
  have h00 : N1R * (N2S * W) + N2R * (-(N1S * W)) = 1 := by
    rw [Matrix.mul_neg, ← sub_eq_add_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.sub_mul,
      hC, hW]
  have h01 : N1R * (N2S * W * N1R - 1) + N2R * (-(N1S * W * N1R)) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    have : N1R * N2S * W * N1R - N2R * N1S * W * N1R = N1R := by
      rw [← Matrix.sub_mul, ← Matrix.sub_mul, hC, hW, Matrix.one_mul]
    rw [sub_add_eq_add_sub, ← sub_eq_add_neg, this, sub_self]
  have h02 : N1R * (N2S * W * N2R) + N2R * (-(N1S * W * N2R) - 1) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    have : N1R * N2S * W * N2R - N2R * N1S * W * N2R = N2R := by
      rw [← Matrix.sub_mul, ← Matrix.sub_mul, hC, hW, Matrix.one_mul]
    rw [show ∀ a b c : Matrix ι (Fin d) F, a + (-b - c) = (a - b) - c from
      fun a b c => by abel, this, sub_self]
  have h10 : -(N2S * W) + N2S * W = 0 := by abel
  have h11 : -(N2S * W * N1R - 1) + N2S * (W * N1R) = 1 := by rw [Matrix.mul_assoc]; abel
  have h12 : -(N2S * W * N2R) + N2S * (W * N2R) = 0 := by rw [Matrix.mul_assoc]; abel
  have h20 : -(-(N1S * W)) + (-N1S) * W = 0 := by rw [Matrix.neg_mul]; abel
  have h21 : -(-(N1S * W * N1R)) + (-N1S) * (W * N1R) = 0 := by
    rw [Matrix.neg_mul, Matrix.mul_assoc]; abel
  have h22 : -(-(N1S * W * N2R) - 1) + (-N1S) * (W * N2R) = 1 := by
    rw [Matrix.neg_mul, Matrix.mul_assoc]; abel
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rcases i with a | y | y <;> rcases j with f | g | h <;>
    simp only [Matrix.submatrix_apply, rowsS, colsS, Sum.elim_inl, Sum.elim_inr, BS,
      Tensor.koszulFirst, h0]
  · have := congrFun (congrFun h00 a) f
    simp [Matrix.mul_apply, Matrix.one_apply, N1R, N2R, N1S, N2S] at this ⊢
    linear_combination this
  · have := congrFun (congrFun h01 a) g
    simp [Matrix.mul_apply, Matrix.one_apply, N1R, N2R, N1S, N2S] at this ⊢
    linear_combination this
  · have := congrFun (congrFun h02 a) h
    simp [Matrix.mul_apply, Matrix.one_apply, N1R, N2R, N1S, N2S] at this ⊢
    linear_combination this
  · have := congrFun (congrFun h10 y) f
    simp [Matrix.mul_apply, Matrix.one_apply, N2S] at this ⊢
  · have := congrFun (congrFun h11 y) g
    simp [Matrix.mul_apply, Matrix.one_apply, N1R, N2S] at this ⊢
    linear_combination this
  · have := congrFun (congrFun h12 y) h
    simp [Matrix.mul_apply, Matrix.one_apply, N2R, N2S] at this ⊢
    linear_combination this
  · have := congrFun (congrFun h20 y) f
    simp [Matrix.mul_apply, Matrix.one_apply, N1S] at this ⊢
  · have := congrFun (congrFun h21 y) g
    simp [Matrix.mul_apply, Matrix.one_apply, N1R, N1S] at this ⊢
    linear_combination this
  · have := congrFun (congrFun h22 y) h
    simp [Matrix.mul_apply, Matrix.one_apply, N2R, N1S] at this ⊢
    linear_combination this

/-- The degree-one Koszul bound with a unit: if `N 0 = 1` and the commutator `N 1 N 2 - N 2 N 1`
has an invertible `r × r` submatrix, then the tensor `(u, y, z) ↦ N u y z` has border rank at
least `(2 d + r) / 2`. -/
theorem koszul_unit_bound (N : Fin 3 → Matrix (Fin d) (Fin d) F) (h0 : N 0 = 1)
    (ρ σ : ι → Fin d) (W : Matrix ι ι F)
    (hW : (N 1 * N 2 - N 2 * N 1).submatrix ρ σ * W = 1) :
    2 * d + Fintype.card ι ≤ 2 * borderRank (fun u y z => N u y z : Tensor 3 d d F) := by
  let eR : Fin (Fintype.card ι + (d + d)) ≃ ι ⊕ (Fin d ⊕ Fin d) :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (Fintype.equivFin ι).symm finSumFinEquiv.symm)
  let eC : Fin (Fintype.card ι + (d + d)) ≃ Fin d ⊕ (Fin d ⊕ ι) :=
    (finCongr (by omega : Fintype.card ι + (d + d) = d + (d + Fintype.card ι))).trans
      (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _)
        (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin ι).symm))))
  have h := NaturalFlattening.koszulFirst.le_borderRank_of_mul_eq_one
    (fun u y z => N u y z : Tensor 3 d d F) (rowsS ρ ∘ eR) (colsS σ ∘ eC)
    ((BS N ρ σ W).submatrix eC eR) (by
      have hk := KS_mul_BS N h0 ρ σ W hW
      change (Tensor.koszulFirst (fun u y z => N u y z : Tensor 3 d d F)).submatrix
        (rowsS ρ ∘ eR) (colsS σ ∘ eC) * (BS N ρ σ W).submatrix eC eR = 1
      rw [← Matrix.submatrix_submatrix, Matrix.submatrix_mul_equiv, hk, Matrix.submatrix_one_equiv])
  have : (3 - 1 : ℕ) = 2 := rfl
  rw [this] at h
  omega


open Module in
/-- A sum over a basis expansion: `∑_w u_w (g b_w)_z = (g u)_z`. -/
theorem sum_repr_lin {A : Type*} [AddCommGroup A] [Module F A]
    (b : Basis (Fin d) F A) (u : A) (g : A →ₗ[F] A) (z : Fin d) :
    ∑ w, b.repr u w * b.repr (g (b w)) z = b.repr (g u) z := by
  conv_rhs => rw [← b.sum_repr u]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul]

open Module in
/-- The Koszul bound with a unit for a bilinear map `f : M × A → A`: if `f X₀` is the identity and
`f X₂ (f X₁ b_{ρ a}) - f X₁ (f X₂ b_{ρ a})` has coordinate `s a ≠ 0` at `σ a` and `0` at every
`σ a'` with `a' ≠ a`, then `f` has border rank at least `(2 d + |ι|)/2`. -/
theorem koszul_unit_endo {M A : Type*} [AddCommGroup M] [Module F M] [Module.Finite F M]
    [AddCommGroup A] [Module F A] [Module.Finite F A] {m : ℕ}
    (bM : Basis (Fin m) F M) (b : Basis (Fin d) F A) (f : M →ₗ[F] A →ₗ[F] A) (X0 X1 X2 : M)
    (h0 : ∀ y, f X0 y = y) (ρ σ : ι → Fin d) (s : ι → F) (hs : ∀ a, s a ≠ 0)
    (hc : ∀ a a', b.repr (f X2 (f X1 (b (ρ a))) - f X1 (f X2 (b (ρ a)))) (σ a') =
      if a = a' then s a else 0) :
    2 * d + Fintype.card ι ≤ 2 * bilinearBorderRank f := by
  let X : Fin 3 → M := ![X0, X1, X2]
  have e0 : X 0 = X0 := rfl
  have e1 : X 1 = X1 := rfl
  have e2 : X 2 = X2 := rfl
  let N : Fin 3 → Matrix (Fin d) (Fin d) F := fun u =>
    Matrix.of fun y z => b.repr (f (X u) (b y)) z
  have hN0 : N 0 = 1 := by
    ext y z
    simp only [N, e0, Matrix.of_apply, h0, Basis.repr_self, Matrix.one_apply, Finsupp.single_apply]
  have hW : (N 1 * N 2 - N 2 * N 1).submatrix ρ σ * Matrix.diagonal (fun a => (s a)⁻¹) = 1 := by
    ext a a'
    rw [Matrix.mul_diagonal, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.mul_apply]
    simp only [N, Matrix.of_apply, e1, e2]
    rw [sum_repr_lin, sum_repr_lin, ← Finsupp.sub_apply, ← map_sub, hc, Matrix.one_apply]
    split_ifs with h
    · subst h; exact mul_inv_cancel₀ (hs a)
    · exact zero_mul _
  have hb := koszul_unit_bound N hN0 ρ σ _ hW
  have hT : (fun u y z => N u y z : Tensor 3 d d F) =
      Tensor.mapFirst (fun u x => bM.repr (X u) x) (bilinearTensor bM b b f) := by
    funext u y z
    simp only [N, Matrix.of_apply, Tensor.mapFirst, bilinearTensor]
    conv_lhs => rw [← bM.sum_repr (X u)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [hT] at hb
  rw [bilinearBorderRank_eq bM b b f]
  exact hb.trans (Nat.mul_le_mul_left 2
    (borderRank_le_iff.mpr ((borderRankLE_borderRank _).mapFirst _)))

end Koszul

open Catalogue

/-- Coordinates of the Toeplitz product of one diagonal with one matrix unit. -/
theorem toep_single {n p : ℕ} (sd : ℕ) (hs : sd < 2 * n - 1) (j : Fin n) (c : Fin p)
    (i : Fin n) (c' : Fin p) :
    toeplitzTimesDenseMatrixMultiplication ℂ n p (Pi.single ⟨sd, hs⟩ 1)
        (Pi.single (finProdFinEquiv (j, c)) 1) (finProdFinEquiv (i, c')) =
      if (i : ℕ) + (n - 1) = sd + j ∧ c' = c then 1 else 0 := by
  simp only [toeplitzTimesDenseMatrixMultiplication, LinearMap.mk₂_apply, vecOfMatrix,
    Matrix.mul_apply, Matrix.of_apply, denseOfCoords, Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single j]
  · have hj := j.isLt
    by_cases h1 : c' = c
    · subst h1
      by_cases h2 : (i : ℕ) + (n - 1) = sd + j
      · simp [h2]
      · have h3 : ¬ ((i : ℕ) + (n - 1) - j = sd) := by omega
        simp [h2, h3]
    · simp [Pi.single_apply, h1]
  · intro j' _ hj'
    simp [Pi.single_apply, hj']
  · simp

theorem toep_some {n p : ℕ} (sd : ℕ) (hs : sd < 2 * n - 1) (j : Fin n) (c : Fin p) (j' : Fin n)
    (h : (j' : ℕ) + (n - 1) = sd + j) :
    toeplitzTimesDenseMatrixMultiplication ℂ n p (Pi.single ⟨sd, hs⟩ 1)
        (Pi.single (finProdFinEquiv (j, c)) 1) = Pi.single (finProdFinEquiv (j', c)) 1 := by
  funext z
  obtain ⟨⟨i, c'⟩, rfl⟩ := finProdFinEquiv.surjective z
  rw [toep_single]
  simp only [Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  have hiff : ((i : ℕ) + (n - 1) = sd + j ∧ c' = c) ↔ (i = j' ∧ c' = c) :=
    ⟨fun ⟨h1, h2⟩ => ⟨Fin.ext (by omega), h2⟩, fun ⟨h1, h2⟩ => ⟨by subst h1; omega, h2⟩⟩
  exact if_congr hiff rfl rfl

theorem toep_none {n p : ℕ} (sd : ℕ) (hs : sd < 2 * n - 1) (j : Fin n) (c : Fin p)
    (h : ∀ j' : Fin n, (j' : ℕ) + (n - 1) ≠ sd + j) :
    toeplitzTimesDenseMatrixMultiplication ℂ n p (Pi.single ⟨sd, hs⟩ 1)
        (Pi.single (finProdFinEquiv (j, c)) 1) = 0 := by
  funext z
  obtain ⟨⟨i, c'⟩, rfl⟩ := finProdFinEquiv.surjective z
  rw [toep_single]
  have : ¬ ((i : ℕ) + (n - 1) = sd + j ∧ c' = c) := fun hh => h i hh.1
  simp only [this, ↓reduceIte, Pi.zero_apply]

theorem toep_bound (n p : ℕ) (hn : 1 ≤ n) :
    2 * (n * p) + 2 * (n / 2) * p ≤
      2 * bilinearBorderRank (toeplitzTimesDenseMatrixMultiplication ℂ n p) := by
  classical
  set k := n / 2 with hkdef
  have hk : 2 * k ≤ n := by omega
  let f := toeplitzTimesDenseMatrixMultiplication ℂ n p
  let b := Pi.basisFun ℂ (Fin (n * p))
  let X0 : Fin (2 * n - 1) → ℂ := Pi.single ⟨n - 1, by omega⟩ 1
  let X1 : Fin (2 * n - 1) → ℂ := Pi.single ⟨n - 1 + k, by omega⟩ 1
  let X2 : Fin (2 * n - 1) → ℂ := Pi.single ⟨n - 1 - k, by omega⟩ 1
  have hb : ∀ y : Fin (n * p), b y = Pi.single (finProdFinEquiv
      ((finProdFinEquiv.symm y).1, (finProdFinEquiv.symm y).2)) 1 := fun y => by
    simp only [b, Pi.basisFun_apply, Prod.mk.eta, Equiv.apply_symm_apply]
  have h0 : ∀ y, f X0 y = y := by
    have : f X0 = LinearMap.id := b.ext fun y => by
      rw [hb, LinearMap.id_apply]
      exact toep_some _ _ _ _ _ (by omega)
    intro y
    rw [this, LinearMap.id_apply]
  let row : Fin (2 * k) → Fin n := fun a =>
    ⟨if (a : ℕ) < k then a else a + (n - 2 * k), by have := a.isLt; split_ifs <;> omega⟩
  let ρ : Fin (2 * k) × Fin p → Fin (n * p) := fun a => finProdFinEquiv (row a.1, a.2)
  have hρ : ∀ a a', ρ a = ρ a' → a = a' := by
    intro a a' h
    have h' := finProdFinEquiv.injective h
    simp only [Prod.mk.injEq, row, Fin.ext_iff] at h'
    obtain ⟨h1, h2⟩ := h'
    refine Prod.ext (Fin.ext ?_) (Fin.ext h2)
    have := a.1.isLt
    have := a'.1.isLt
    split_ifs at h1 <;> omega
  have hc : ∀ a a', b.repr (f X2 (f X1 (b (ρ a))) - f X1 (f X2 (b (ρ a)))) (ρ a') =
      if a = a' then (if (a.1 : ℕ) < k then (1 : ℂ) else -1) else 0 := by
    intro a a'
    have hb' : b (ρ a) = Pi.single (finProdFinEquiv (row a.1, a.2)) 1 := by simp [b, ρ]
    rw [hb']
    have ha := a.1.isLt
    by_cases hlt : (a.1 : ℕ) < k
    · have hr : ((row a.1 : Fin n) : ℕ) = a.1 := by simp [row, hlt]
      have s1 : f X1 (Pi.single (finProdFinEquiv (row a.1, a.2)) 1) =
          Pi.single (finProdFinEquiv (⟨a.1 + k, by omega⟩, a.2)) 1 :=
        toep_some _ _ _ _ _ (by simp only [hr]; omega)
      have s2 : f X2 (Pi.single (finProdFinEquiv (⟨a.1 + k, by omega⟩, a.2)) 1) =
          Pi.single (finProdFinEquiv (row a.1, a.2)) 1 :=
        toep_some _ _ _ _ _ (by simp only [hr]; omega)
      have s3 : f X2 (Pi.single (finProdFinEquiv (row a.1, a.2)) 1) = 0 :=
        toep_none _ _ _ _ (fun j' => by simp only [hr]; omega)
      rw [s1, s2, s3, map_zero, sub_zero]
      simp only [b, Pi.basisFun_repr, Pi.single_apply, hlt, ite_true]
      by_cases haa : a = a'
      · subst haa; simp [ρ]
      · have : ¬ ρ a' = finProdFinEquiv (row a.1, a.2) := fun e => haa (hρ a' a e).symm
        simp [this, haa]
    · have hr : ((row a.1 : Fin n) : ℕ) = a.1 + (n - 2 * k) := by simp [row, hlt]
      have s1 : f X1 (Pi.single (finProdFinEquiv (row a.1, a.2)) 1) = 0 :=
        toep_none _ _ _ _ (fun j' => by have := j'.isLt; simp only [hr]; omega)
      have s2 : f X2 (Pi.single (finProdFinEquiv (row a.1, a.2)) 1) =
          Pi.single (finProdFinEquiv (⟨a.1 + (n - 2 * k) - k, by omega⟩, a.2)) 1 :=
        toep_some _ _ _ _ _ (by simp only [hr]; omega)
      have s3 : f X1 (Pi.single (finProdFinEquiv (⟨a.1 + (n - 2 * k) - k, by omega⟩, a.2)) 1) =
          Pi.single (finProdFinEquiv (row a.1, a.2)) 1 :=
        toep_some _ _ _ _ _ (by simp only [hr]; omega)
      rw [s1, s2, s3, map_zero, zero_sub]
      simp only [b, Pi.basisFun_repr, Pi.neg_apply, Pi.single_apply, hlt, ite_false]
      by_cases haa : a = a'
      · subst haa; simp [ρ]
      · have : ¬ ρ a' = finProdFinEquiv (row a.1, a.2) := fun e => haa (hρ a' a e).symm
        simp [this, haa]
  have h := koszul_unit_endo (Pi.basisFun ℂ (Fin (2 * n - 1))) b f X0 X1 X2 h0 ρ ρ
    (fun a => if (a.1 : ℕ) < k then (1 : ℂ) else -1)
    (fun a => by split_ifs <;> norm_num) hc
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  have e : 2 * k * p = 2 * (n / 2) * p := rfl
  linarith

theorem toep_main (n p : ℕ) :
    (((n : ℚ) * (p : ℚ)) + ((p : ℚ) * ((⌊((n : ℚ) / (2 : ℚ))⌋ : ℤ) : ℚ))) ≤ ((OpenTanuki.bilinearBorderRank (Catalogue.toeplitzTimesDenseMatrixMultiplication ℂ n p) : ℕ) : ℚ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hb := toep_bound n p hn
  generalize OpenTanuki.bilinearBorderRank (Catalogue.toeplitzTimesDenseMatrixMultiplication ℂ n p) = B at hb ⊢
  have hfl : ⌊(n : ℚ) / (2 : ℚ)⌋ = ((n / 2 : ℕ) : ℤ) := by
    have := Rat.floor_natCast_div_natCast n 2
    rw [Nat.cast_ofNat] at this
    rw [this]
    push_cast
    rfl
  rw [hfl]
  have h2 : n * p + p * (n / 2) ≤ B := by nlinarith [hb]
  exact_mod_cast h2

theorem main (n p : ℕ) :
    (((n : ℚ) * (p : ℚ)) + ((p : ℚ) * ((⌊((n : ℚ) / (2 : ℚ))⌋ : ℤ) : ℚ))) ≤ ((OpenTanuki.bilinearRank (Catalogue.toeplitzTimesDenseMatrixMultiplication ℂ n p) : ℕ) : ℚ) := by
  have h := toep_main n p
  have hle := OpenTanuki.bilinearBorderRank_le_bilinearRank
    (Catalogue.toeplitzTimesDenseMatrixMultiplication ℂ n p)
  have hq : ((OpenTanuki.bilinearBorderRank (Catalogue.toeplitzTimesDenseMatrixMultiplication ℂ n p) : ℕ) : ℚ) ≤
      ((OpenTanuki.bilinearRank (Catalogue.toeplitzTimesDenseMatrixMultiplication ℂ n p) : ℕ) : ℚ) := by
    exact_mod_cast hle
  linarith

end MatrixAlgebras.R002551