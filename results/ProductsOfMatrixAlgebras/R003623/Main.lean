import Catalogue.ProductsOfMatrixAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Bilinear.Quantities
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Rat.Floor
import OpenTanuki.Border.Flattening
import OpenTanuki.Border.Transform

/-! The unit Koszul bound for `p` independent products of `q × q` matrices, `q ≥ 2`: restrict the
first factor to `(I, …, I)`, `(D, …, D)` with `D = diag(0, …, q-1)`, and the cyclic shift `P` in every
block. The commutator `PD - DP` is a permutation times an invertible diagonal, so the commutator of
the slices has rank `p q²`, and the border rank is at least `3 p q² / 2`. -/

namespace ProductsOfMatrixAlgebras.R003623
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


end Koszul

open Catalogue

variable {p q : ℕ}

/-- The coordinate of entry `(a, b)` of block `k`. -/
def blk (k : Fin p) (a b : Fin q) : Fin (p * (q * q)) := finProdFinEquiv (k, finProdFinEquiv (a, b))

theorem blk_surj (x : Fin (p * (q * q))) : ∃ k a b, x = blk k a b := by
  refine ⟨(finProdFinEquiv.symm x).1, (finProdFinEquiv.symm (finProdFinEquiv.symm x).2).1,
    (finProdFinEquiv.symm (finProdFinEquiv.symm x).2).2, ?_⟩
  simp only [blk, Prod.mk.eta, Equiv.apply_symm_apply]

theorem blk_inj {k k' : Fin p} {a a' b b' : Fin q} :
    blk k a b = blk k' a' b' ↔ k = k' ∧ a = a' ∧ b = b' := by
  simp [blk, Prod.ext_iff]

theorem blk_a (k : Fin p) (a b : Fin q) :
    (finProdFinEquiv.symm (finProdFinEquiv.symm (blk k a b)).2).1 = a := by simp [blk]

theorem blk_b (k : Fin p) (a b : Fin q) :
    (finProdFinEquiv.symm (finProdFinEquiv.symm (blk k a b)).2).2 = b := by simp [blk]

theorem sim_blk (k k' k'' : Fin p) (a a' b b' c c' : Fin q) :
    Tensor.simMatMul ℂ p q (blk k a b) (blk k' b' c) (blk k'' a' c') =
      if k = k'' ∧ k' = k'' ∧ a = a' ∧ b = b' ∧ c = c' then 1 else 0 := by
  simp only [Tensor.simMatMul, blk, Equiv.symm_apply_apply, Tensor.matMul_apply]
  by_cases h1 : k = k'' <;> by_cases h2 : k' = k'' <;> simp [h1, h2]

/-- The sum over the coordinates as a sum over blocks and entries. -/
theorem sum_blk (G : Fin (p * (q * q)) → ℂ) :
    ∑ x, G x = ∑ k : Fin p, ∑ a : Fin q, ∑ b : Fin q, G (blk k a b) := by
  rw [← (finProdFinEquiv : Fin p × Fin (q * q) ≃ _).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← (finProdFinEquiv : Fin q × Fin q ≃ _).sum_comp, Fintype.sum_prod_type]
  rfl

/-- The slice of the tensor at the element with block matrices `X a b`. -/
noncomputable def Nm (X : Fin q → Fin q → ℂ) : Matrix (Fin (p * (q * q))) (Fin (p * (q * q))) ℂ :=
  fun y z => ∑ x, (X (finProdFinEquiv.symm (finProdFinEquiv.symm x).2).1
    (finProdFinEquiv.symm (finProdFinEquiv.symm x).2).2) * Tensor.simMatMul ℂ p q x y z

theorem Nm_blk (X : Fin q → Fin q → ℂ) (k k' : Fin p) (b' c a' c' : Fin q) :
    Nm X (blk k b' c) (blk k' a' c') = if k = k' ∧ c = c' then X a' b' else 0 := by
  unfold Nm
  rw [sum_blk]
  simp only [blk_a, blk_b, sim_blk]
  by_cases h : k = k' ∧ c = c'
  · obtain ⟨rfl, rfl⟩ := h
    rw [Finset.sum_eq_single k (fun k'' _ hk => by simp [hk]) (by simp)]
    rw [Finset.sum_eq_single a' (fun a _ ha => by simp [ha]) (by simp)]
    rw [Finset.sum_eq_single b' (fun b _ hb => by simp [hb]) (by simp)]
    simp
  · have h' : ¬ (k = k' ∧ c = c') := h
    simp only [h', ↓reduceIte]
    refine Finset.sum_eq_zero fun k'' _ => Finset.sum_eq_zero fun a _ =>
      Finset.sum_eq_zero fun b _ => ?_
    have : ¬ (k'' = k' ∧ k = k' ∧ a = a' ∧ b = b' ∧ c = c') := fun hh => h' ⟨hh.2.1, hh.2.2.2.2⟩
    simp [this]

theorem Nm_mul (X Y : Fin q → Fin q → ℂ) (k k' : Fin p) (b' c a' c' : Fin q) :
    ((Nm (p := p) (q := q) X * Nm (p := p) (q := q) Y :
      Matrix (Fin (p * (q * q))) (Fin (p * (q * q))) ℂ)) (blk k b' c) (blk k' a' c') =
      if k = k' ∧ c = c' then ∑ m, Y a' m * X m b' else 0 := by
  rw [Matrix.mul_apply, sum_blk]
  simp only [Nm_blk]
  by_cases h : k = k' ∧ c = c'
  · obtain ⟨rfl, rfl⟩ := h
    rw [Finset.sum_eq_single k (fun k'' _ hk => by simp [Ne.symm hk]) (by simp)]
    simp only [true_and, ↓reduceIte, and_self]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_eq_single c (fun c'' _ hc => by simp [Ne.symm hc]) (by simp)]
    simp [mul_comm]
  · have h' : ¬ (k = k' ∧ c = c') := h
    simp only [h', ↓reduceIte]
    refine Finset.sum_eq_zero fun k'' _ => Finset.sum_eq_zero fun a _ =>
      Finset.sum_eq_zero fun b _ => ?_
    by_cases h1 : k = k'' ∧ c = b
    · obtain ⟨rfl, rfl⟩ := h1
      have : ¬ (k = k' ∧ c = c') := h'
      simp [this]
    · simp [h1]

/-- The cyclic successor in `Fin q`. -/
def succQ (hq : 0 < q) (a : Fin q) : Fin q := ⟨((a : ℕ) + 1) % q, Nat.mod_lt _ hq⟩

theorem simultaneous_bound (hq : 2 ≤ q) :
    3 * (p * (q * q)) ≤ 2 * bilinearBorderRank (simultaneousMatrixMultiplication ℂ p q) := by
  classical
  have hq0 : 0 < q := by omega
  let D : Fin q → Fin q → ℂ := fun a b => if a = b then ((a : ℕ) : ℂ) else 0
  let P : Fin q → Fin q → ℂ := fun a b => if b = succQ hq0 a then 1 else 0
  let I : Fin q → Fin q → ℂ := fun a b => if a = b then 1 else 0
  let Xs : Fin 3 → Fin q → Fin q → ℂ := ![I, D, P]
  let N : Fin 3 → Matrix (Fin (p * (q * q))) (Fin (p * (q * q))) ℂ := fun u => Nm (Xs u)
  have h0 : N 0 = 1 := by
    ext y z
    obtain ⟨k, b', c, rfl⟩ := blk_surj y
    obtain ⟨k', a', c', rfl⟩ := blk_surj z
    show Nm I (blk k b' c) (blk k' a' c') = _
    rw [Nm_blk]
    simp only [Matrix.one_apply, blk_inj, I]
    by_cases h1 : k = k'
    · subst h1
      by_cases h2 : c = c'
      · subst h2
        by_cases h3 : a' = b'
        · subst h3; simp
        · simp [h3, Ne.symm h3]
      · simp [h2]
    · simp [h1]
  let ρ : Fin p × Fin q × Fin q → Fin (p * (q * q)) := fun x => blk x.1 (succQ hq0 x.2.1) x.2.2
  let σ : Fin p × Fin q × Fin q → Fin (p * (q * q)) := fun x => blk x.1 x.2.1 x.2.2
  let s : Fin p × Fin q × Fin q → ℂ := fun x => ((succQ hq0 x.2.1 : ℕ) : ℂ) - ((x.2.1 : ℕ) : ℂ)
  have hs : ∀ x, s x ≠ 0 := by
    intro x
    simp only [s, succQ, sub_ne_zero, Ne, Nat.cast_inj]
    have := x.2.1.isLt
    by_cases h : (x.2.1 : ℕ) + 1 < q
    · rw [Nat.mod_eq_of_lt h]; omega
    · rw [show (x.2.1 : ℕ) + 1 = q by omega, Nat.mod_self]; omega
  have hsucc : ∀ a a' : Fin q, succQ hq0 a = succQ hq0 a' → a = a' := by
    intro a a' h
    have h' := congrArg Fin.val h
    simp only [succQ] at h'
    have := a.isLt
    have := a'.isLt
    apply Fin.ext
    by_cases h1 : (a : ℕ) + 1 < q <;> by_cases h2 : (a' : ℕ) + 1 < q
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h'; omega
    · rw [Nat.mod_eq_of_lt h1, show (a' : ℕ) + 1 = q by omega, Nat.mod_self] at h'; omega
    · rw [Nat.mod_eq_of_lt h2, show (a : ℕ) + 1 = q by omega, Nat.mod_self] at h'; omega
    · omega
  have sumPD : ∀ a a' : Fin q, ∑ m, P a' m * D m (succQ hq0 a) =
      if a = a' then ((succQ hq0 a : ℕ) : ℂ) else 0 := by
    intro a a'
    rw [Finset.sum_eq_single (succQ hq0 a') (fun m _ hm => by simp [P, hm]) (by simp)]
    by_cases ha : a = a'
    · subst ha; simp [P, D]
    · have hne : succQ hq0 a' ≠ succQ hq0 a := fun e => ha (hsucc a a' e.symm)
      simp [P, D, hne, ha]
  have sumDP : ∀ a a' : Fin q, ∑ m, D a' m * P m (succQ hq0 a) =
      if a = a' then ((a : ℕ) : ℂ) else 0 := by
    intro a a'
    rw [Finset.sum_eq_single a' (fun m _ hm => by simp [D, Ne.symm hm]) (by simp)]
    by_cases ha : a = a'
    · subst ha; simp [P, D]
    · have hne : succQ hq0 a ≠ succQ hq0 a' := fun e => ha (hsucc a a' e)
      simp [P, D, hne, ha]
  have hW : (N 1 * N 2 - N 2 * N 1).submatrix ρ σ * Matrix.diagonal (fun x => (s x)⁻¹) = 1 := by
    ext x x'
    obtain ⟨k, a, c⟩ := x
    obtain ⟨k', a', c'⟩ := x'
    rw [Matrix.mul_diagonal, Matrix.submatrix_apply, Matrix.sub_apply]
    show (((Nm (p := p) D * Nm (p := p) P : Matrix (Fin (p * (q * q))) (Fin (p * (q * q))) ℂ))
        (blk k (succQ hq0 a) c) (blk k' a' c') -
      ((Nm (p := p) P * Nm (p := p) D : Matrix (Fin (p * (q * q))) (Fin (p * (q * q))) ℂ))
        (blk k (succQ hq0 a) c) (blk k' a' c')) * (s (k', a', c'))⁻¹ = _
    rw [Nm_mul, Nm_mul, Matrix.one_apply, sumPD, sumDP]
    by_cases h : k = k' ∧ c = c'
    · obtain ⟨rfl, rfl⟩ := h
      by_cases ha : a = a'
      · subst ha
        simp only [and_self, ↓reduceIte]
        exact mul_inv_cancel₀ (hs (k, a, c))
      · have : ¬ ((k, a, c) = (k, a', c)) := fun e => ha (by simp at e; exact e)
        simp [ha, this]
    · have : ¬ ((k, a, c) = (k', a', c')) := fun e => h (by simp at e; exact ⟨e.1, e.2.2⟩)
      simp [h, this]
  have hb := koszul_unit_bound N h0 ρ σ _ hW
  have hT : (fun u y z => N u y z : Tensor 3 (p * (q * q)) (p * (q * q)) ℂ) =
      Tensor.mapFirst (fun u x => Xs u (finProdFinEquiv.symm (finProdFinEquiv.symm x).2).1
        (finProdFinEquiv.symm (finProdFinEquiv.symm x).2).2) (Tensor.simMatMul ℂ p q) := by
    funext u y z
    rfl
  rw [hT] at hb
  rw [simultaneousMatrixMultiplication, OpenTanuki.Phase1.bilinearBorderRank_tensorBilin]
  have hle := Nat.mul_le_mul_left 2
    (borderRank_le_iff.mpr ((borderRankLE_borderRank (Tensor.simMatMul ℂ p q)).mapFirst
      (fun u x => Xs u (finProdFinEquiv.symm (finProdFinEquiv.symm x).2).1
        (finProdFinEquiv.symm (finProdFinEquiv.symm x).2).2)))
  simp only [Fintype.card_prod, Fintype.card_fin] at hb
  omega

/-- For `q ≥ 2`, the border rank of `p` independent `q × q` matrix products is at least `3pq²/2`. -/
theorem main (p q : ℕ) (h_q : 2 ≤ q) :
    ((⌈((((3 : ℚ) * (p : ℚ)) * ((q : ℚ) ^ 2)) / (2 : ℚ))⌉ : ℤ) : ℚ) ≤ ((OpenTanuki.bilinearBorderRank (Catalogue.simultaneousMatrixMultiplication ℂ p q) : ℕ) : ℚ) := by
  have hb := simultaneous_bound (p := p) h_q
  generalize OpenTanuki.bilinearBorderRank (Catalogue.simultaneousMatrixMultiplication ℂ p q) = B at hb ⊢
  have hq : ((3 * (p * (q * q)) : ℕ) : ℚ) ≤ ((2 * B : ℕ) : ℚ) := by exact_mod_cast hb
  push_cast at hq
  have hc : ⌈(3 : ℚ) * p * (q : ℚ) ^ 2 / 2⌉ ≤ (B : ℤ) := Int.ceil_le.mpr (by push_cast; nlinarith)
  exact_mod_cast hc

end ProductsOfMatrixAlgebras.R003623