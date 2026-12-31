import Catalogue.TruncatedFreeAssociativeAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Field.GeomSum
import OpenTanuki.Border.Flattening
import OpenTanuki.Border.Transform

/-! A degree-one Koszul flattening with a unit. Restrict the first factor to `1`, `x_1` and `x_2`.
The commutator of left multiplication by `x_1` and by `x_2` sends a word `w` of length at most
`d - 2` to `x_2 x_1 w - x_1 x_2 w`, and the words `x_2 x_1 w` give a diagonal minor of size
`H(d - 2) = 1 + r + ⋯ + r^(d-2)`. So the border rank is at least `(2 H(d) + H(d - 2))/2`. -/

namespace TruncatedFreeAssociativeAlgebras.R003777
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
/-- The Koszul bound for a bilinear map `f` on a space with basis `b`: if `f (X 0) y = y` for all
`y`, and the commutator of the matrices of `y ↦ f (X 1) y` and `y ↦ f (X 2) y` has an invertible
`r × r` submatrix, then `f` has border rank at least `(2 d + r) / 2`. -/
theorem koszul_unit_bilinear {A : Type*} [AddCommGroup A] [Module F A] [Module.Finite F A]
    (b : Basis (Fin d) F A) (f : A →ₗ[F] A →ₗ[F] A) (X : Fin 3 → A)
    (h0 : ∀ y, f (X 0) y = y) (ρ σ : ι → Fin d) (W : Matrix ι ι F)
    (hW : (Matrix.of (fun y z => b.repr (f (X 1) (b y)) z) *
        Matrix.of (fun y z => b.repr (f (X 2) (b y)) z) -
        Matrix.of (fun y z => b.repr (f (X 2) (b y)) z) *
        Matrix.of (fun y z => b.repr (f (X 1) (b y)) z)).submatrix ρ σ * W = 1) :
    2 * d + Fintype.card ι ≤ 2 * bilinearBorderRank f := by
  let N : Fin 3 → Matrix (Fin d) (Fin d) F := fun u => Matrix.of fun y z => b.repr (f (X u) (b y)) z
  have hN0 : N 0 = 1 := by
    ext y z
    simp only [N, Matrix.of_apply, h0, Basis.repr_self, Matrix.one_apply, Finsupp.single_apply]
  have hb := koszul_unit_bound N hN0 ρ σ W hW
  have hT : (fun u y z => N u y z : Tensor 3 d d F) =
      Tensor.mapFirst (fun u x => b.repr (X u) x) (bilinearTensor b b b f) := by
    funext u y z
    simp only [N, Matrix.of_apply, Tensor.mapFirst, bilinearTensor]
    conv_lhs => rw [← b.sum_repr (X u)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.coe_finsetSum,
      Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [hT] at hb
  rw [bilinearBorderRank_eq b b b f]
  exact hb.trans (Nat.mul_le_mul_left 2
    (borderRank_le_iff.mpr ((borderRankLE_borderRank _).mapFirst _)))


open Module in
/-- A sum over a basis expansion: `∑_w u_w (X b_w)_z = (X u)_z`. -/
theorem sum_repr_mul {A : Type*} [Ring A] [Module F A] [SMulCommClass F A A]
    (b : Basis (Fin d) F A) (u X : A) (z : Fin d) :
    ∑ w, b.repr u w * b.repr (X * b w) z = b.repr (X * u) z := by
  conv_rhs => rw [← b.sum_repr u]
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]

open Module in
/-- The Koszul bound with a unit for the product of a ring: if `X₂ (X₁ b_{ρ a}) - X₁ (X₂ b_{ρ a})`
has coordinate `s a ≠ 0` at `σ a` and `0` at every `σ a'` with `a' ≠ a`, then the product has
border rank at least `(2 d + |ι|)/2`. -/
theorem koszul_unit_mul {A : Type*} [Ring A] [Module F A] [Module.Finite F A]
    [SMulCommClass F A A] [IsScalarTower F A A]
    (b : Basis (Fin d) F A) (X1 X2 : A) (ρ σ : ι → Fin d) (s : ι → F) (hs : ∀ a, s a ≠ 0)
    (hc : ∀ a a', b.repr (X2 * (X1 * b (ρ a)) - X1 * (X2 * b (ρ a))) (σ a') =
      if a = a' then s a else 0) :
    2 * d + Fintype.card ι ≤ 2 * bilinearBorderRank (LinearMap.mul F A) := by
  have e0 : (![1, X1, X2] : Fin 3 → A) 0 = 1 := rfl
  have e1 : (![1, X1, X2] : Fin 3 → A) 1 = X1 := rfl
  have e2 : (![1, X1, X2] : Fin 3 → A) 2 = X2 := rfl
  refine koszul_unit_bilinear b (LinearMap.mul F A) ![1, X1, X2]
    (fun y => by rw [e0, LinearMap.mul_apply', one_mul]) ρ σ
    (Matrix.diagonal fun a => (s a)⁻¹) ?_
  ext a a'
  rw [Matrix.mul_diagonal, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.mul_apply]
  simp only [Matrix.of_apply, LinearMap.mul_apply', e1, e2]
  rw [sum_repr_mul, sum_repr_mul, ← Finsupp.sub_apply, ← map_sub, hc, Matrix.one_apply]
  split_ifs with h
  · subst h; exact mul_inv_cancel₀ (hs a)
  · exact zero_mul _

/-- A product of two basis vectors of `StructAlg R T` whose structure constants vanish except at
`k₀`. -/
theorem structAlg_basis_mul {R : Type*} [CommRing R] {d : ℕ} {T : Tensor d d d R}
    (i j k0 : Fin d) (s : R) (h : ∀ k, T i j k = if k = k0 then s else 0) :
    (Catalogue.StructAlg.basis i : Catalogue.StructAlg R T) * Catalogue.StructAlg.basis j =
      s • Catalogue.StructAlg.basis k0 := by
  have hb : ∀ i k : Fin d, (Catalogue.StructAlg.basis i : Catalogue.StructAlg R T) k =
      if k = i then 1 else 0 := fun i k => by
    have := Catalogue.StructAlg.basis_repr (T := T) (Catalogue.StructAlg.basis i) k
    rw [Module.Basis.repr_self, Finsupp.single_apply] at this
    exact this.symm.trans (if_congr eq_comm rfl rfl)
  refine Catalogue.StructAlg.ext fun k => ?_
  rw [Catalogue.StructAlg.mul_apply, Catalogue.StructAlg.smul_apply]
  simp [hb, h]

end Koszul

open Catalogue TruncatedFreeAssociativeAlgebras

theorem tf_word_ext {r d : ℕ} {u v : Word r d} (h1 : (u.1 : ℕ) = v.1) (h2 : (u.2 : ℕ) = v.2) :
    u = v := by
  obtain ⟨l, N⟩ := u
  obtain ⟨l', N'⟩ := v
  obtain rfl : l = l' := Fin.ext h1
  simp only at h2
  obtain rfl : N = N' := Fin.ext h2
  rfl

/-- The product of two basis words is their concatenation. -/
theorem tf_mul {r d : ℕ} (u v w : Word r d) (hw : IsConcat r d u v w) :
    TruncatedFreeAssociativeAlgebras.basis r d ℂ ((wordEquiv r d).symm u) *
      TruncatedFreeAssociativeAlgebras.basis r d ℂ ((wordEquiv r d).symm v) =
    TruncatedFreeAssociativeAlgebras.basis r d ℂ ((wordEquiv r d).symm w) := by
  have h := structAlg_basis_mul (T := TruncatedFreeAssociativeAlgebras.tensor r d ℂ)
    ((wordEquiv r d).symm u) ((wordEquiv r d).symm v) ((wordEquiv r d).symm w) 1 (fun k => by
      simp only [TruncatedFreeAssociativeAlgebras.tensor, Catalogue.HopfQuiverLocal.numbered,
        Catalogue.HopfQuiverLocal.relTensor, Equiv.apply_symm_apply]
      by_cases hk : k = (wordEquiv r d).symm w
      · subst hk
        simp only [Equiv.apply_symm_apply, hw, ite_true]
      · have : ¬ IsConcat r d u v (wordEquiv r d k) := fun h => hk (by
          rw [Equiv.eq_symm_apply]
          exact tf_word_ext (by rw [← h.1, ← hw.1]) (by rw [← h.2, ← hw.2]))
        simp only [this, hk, ite_false])
  rw [one_smul] at h
  exact h

theorem tf_bound (r d : ℕ) (hr : 2 ≤ r) (hd : 2 ≤ d) :
    2 * (∑ l : Fin (d + 1), r ^ (l : ℕ)) + (∑ l : Fin (d - 2 + 1), r ^ (l : ℕ)) ≤
      2 * bilinearBorderRank (truncatedFreeAssociativeMultiplication r d ℂ) := by
  classical
  have hp : ∀ l : ℕ, r ^ (l + 1) = r * r ^ l := fun l => by ring
  let x1 : Word r d := ⟨⟨1, by omega⟩, ⟨0, by simp; omega⟩⟩
  let x2 : Word r d := ⟨⟨1, by omega⟩, ⟨1, by simp; omega⟩⟩
  let emb : Word r (d - 2) → Word r d := fun w => ⟨⟨w.1, by omega⟩, w.2⟩
  let a1 : Word r (d - 2) → Word r d := fun w => ⟨⟨w.1 + 1, by omega⟩, ⟨w.2, by
    show (w.2 : ℕ) < r ^ ((w.1 : ℕ) + 1)
    have := w.2.isLt; have := hp w.1; have := Nat.one_le_two_pow (n := 0); nlinarith⟩⟩
  let a2 : Word r (d - 2) → Word r d := fun w => ⟨⟨w.1 + 1, by omega⟩, ⟨r ^ (w.1 : ℕ) + w.2, by
    show r ^ (w.1 : ℕ) + w.2 < r ^ ((w.1 : ℕ) + 1)
    have := w.2.isLt; have := hp w.1; nlinarith⟩⟩
  let s1 : Word r (d - 2) → Word r d := fun w => ⟨⟨w.1 + 2, by omega⟩,
    ⟨r ^ ((w.1 : ℕ) + 1) + w.2, by
      show r ^ ((w.1 : ℕ) + 1) + w.2 < r ^ ((w.1 : ℕ) + 2)
      have h0 := w.2.isLt
      rw [show r ^ ((w.1 : ℕ) + 2) = r * (r * r ^ (w.1 : ℕ)) by ring, hp]
      have := Nat.mul_le_mul_right (r * r ^ (w.1 : ℕ)) hr
      have := Nat.mul_le_mul_right (r ^ (w.1 : ℕ)) hr
      linarith⟩⟩
  let s2 : Word r (d - 2) → Word r d := fun w => ⟨⟨w.1 + 2, by omega⟩, ⟨r ^ (w.1 : ℕ) + w.2, by
      show r ^ (w.1 : ℕ) + w.2 < r ^ ((w.1 : ℕ) + 2)
      have h0 := w.2.isLt
      rw [show r ^ ((w.1 : ℕ) + 2) = r * (r * r ^ (w.1 : ℕ)) by ring]
      have := Nat.mul_le_mul_right (r * r ^ (w.1 : ℕ)) hr
      have := Nat.mul_le_mul_right (r ^ (w.1 : ℕ)) hr
      linarith⟩⟩
  have C1 : ∀ w, IsConcat r d x1 (emb w) (a1 w) := fun w => ⟨by simp [x1, emb, a1]; omega,
    by simp [x1, emb, a1]⟩
  have C2 : ∀ w, IsConcat r d x2 (a1 w) (s1 w) := fun w => ⟨by simp [x2, a1, s1]; omega,
    by simp [x2, a1, s1]⟩
  have C3 : ∀ w, IsConcat r d x2 (emb w) (a2 w) := fun w => ⟨by simp [x2, emb, a2]; omega,
    by simp [x2, emb, a2]⟩
  have C4 : ∀ w, IsConcat r d x1 (a2 w) (s2 w) := fun w => ⟨by simp [x1, a2, s2]; omega,
    by simp [x1, a2, s2]⟩
  have hσ : ∀ a a', s1 a = s1 a' → a = a' := by
    intro a a' h
    have h1 := congrArg (fun w : Word r d => (w.1 : ℕ)) h
    have h2 := congrArg (fun w : Word r d => (w.2 : ℕ)) h
    simp only [s1] at h1 h2
    have hl : (a.1 : ℕ) = a'.1 := by omega
    have e : r ^ ((a.1 : ℕ) + 1) = r ^ ((a'.1 : ℕ) + 1) := by rw [hl]
    exact tf_word_ext hl (by omega)
  have hne : ∀ a a', s2 a ≠ s1 a' := by
    intro a a' h
    have h1 := congrArg (fun w : Word r d => (w.1 : ℕ)) h
    have h2 := congrArg (fun w : Word r d => (w.2 : ℕ)) h
    simp only [s1, s2] at h1 h2
    have hl : (a.1 : ℕ) = a'.1 := by omega
    have e : r ^ (a.1 : ℕ) = r ^ (a'.1 : ℕ) := by rw [hl]
    rw [hp] at h2
    have := a.2.isLt
    have := Nat.mul_le_mul_right (r ^ (a'.1 : ℕ)) hr
    linarith
  let b := TruncatedFreeAssociativeAlgebras.basis r d ℂ
  let e := wordEquiv r d
  have h := koszul_unit_mul b (b (e.symm x1)) (b (e.symm x2)) (fun w => e.symm (emb w))
    (fun w => e.symm (s1 w)) (fun _ => (1 : ℂ)) (fun _ => one_ne_zero) (fun a a' => by
      simp only [b, e]
      rw [tf_mul _ _ _ (C1 a), tf_mul _ _ _ (C2 a), tf_mul _ _ _ (C3 a), tf_mul _ _ _ (C4 a)]
      simp only [map_sub, Module.Basis.repr_self, Finsupp.sub_apply, Finsupp.single_apply,
        (wordEquiv r d).symm.injective.eq_iff]
      by_cases haa : a = a'
      · subst haa; simp [hne a a]
      · have : ¬ s1 a = s1 a' := fun e => haa (hσ a a' e)
        simp [this, haa, hne a a'])
  rw [Fintype.card_sigma] at h
  simp only [Fintype.card_fin] at h
  exact h

theorem tf_geom (r n : ℕ) (hr : 2 ≤ r) :
    ((∑ l : Fin n, r ^ (l : ℕ) : ℕ) : ℚ) = ((r : ℚ) ^ n - 1) / ((r : ℚ) - 1) := by
  push_cast
  rw [Fin.sum_univ_eq_sum_range (fun l => (r : ℚ) ^ l) n, geom_sum_eq]
  intro h
  have : (r : ℚ) = ((1 : ℕ) : ℚ) := by simpa using h
  have := Nat.cast_injective this
  omega

theorem main (r d : ℕ) (h_r : 2 ≤ r) (h_d : 3 ≤ d) :
    (((((r : ℚ) ^ (d + 1)) - (1 : ℚ)) / ((r : ℚ) - (1 : ℚ))) + ((⌈((((r : ℚ) ^ (d - 1)) - (1 : ℚ)) / ((2 : ℚ) * ((r : ℚ) - (1 : ℚ))))⌉ : ℤ) : ℚ)) ≤ ((OpenTanuki.bilinearBorderRank (Catalogue.truncatedFreeAssociativeMultiplication r d ℂ) : ℕ) : ℚ) := by
  have hb := tf_bound r d h_r (by omega)
  generalize OpenTanuki.bilinearBorderRank (Catalogue.truncatedFreeAssociativeMultiplication r d ℂ) = B at hb ⊢
  have hd1 : d - 2 + 1 = d - 1 := by omega
  rw [hd1] at hb
  have g1 := tf_geom r (d + 1) h_r
  have g2 := tf_geom r (d - 1) h_r
  have hq : ((2 * (∑ l : Fin (d + 1), r ^ (l : ℕ)) + (∑ l : Fin (d - 1), r ^ (l : ℕ)) : ℕ) : ℚ) ≤
      ((2 * B : ℕ) : ℚ) := by exact_mod_cast hb
  push_cast [Nat.cast_mul] at hq
  rw [← g1]
  have hr1 : (0 : ℚ) < (r : ℚ) - 1 := by
    have : (2 : ℚ) ≤ r := by exact_mod_cast h_r
    linarith
  have e2 : (((r : ℚ) ^ (d - 1)) - (1 : ℚ)) / ((2 : ℚ) * ((r : ℚ) - (1 : ℚ))) =
      ((∑ l : Fin (d - 1), r ^ (l : ℕ) : ℕ) : ℚ) / 2 := by
    rw [g2]; field_simp
  rw [e2]
  set H1 : ℕ := ∑ l : Fin (d + 1), r ^ (l : ℕ) with hH1
  set H2 : ℕ := ∑ l : Fin (d - 1), r ^ (l : ℕ) with hH2
  have hq' : 2 * (H1 : ℚ) + (H2 : ℚ) ≤ 2 * (B : ℚ) := by
    simpa [hH1, hH2] using hq
  have key : ⌈(H2 : ℚ) / 2⌉ ≤ (B : ℤ) - (H1 : ℤ) := by
    rw [Int.ceil_le]
    push_cast
    linarith
  have key' : ((⌈(H2 : ℚ) / 2⌉ : ℤ) : ℚ) ≤ (((B : ℤ) - (H1 : ℤ) : ℤ) : ℚ) := by
    exact_mod_cast key
  push_cast at key'
  linarith

end TruncatedFreeAssociativeAlgebras.R003777