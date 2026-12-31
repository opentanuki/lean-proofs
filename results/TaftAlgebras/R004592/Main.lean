import Catalogue.TaftAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Rat.Floor
import OpenTanuki.Border.Flattening
import OpenTanuki.Border.Transform

/-! A degree-one Koszul flattening with the unit 1 and the generators g and x: the commutator of left multiplication by g and by x is left multiplication by (ζ - 1) g x up to transposition, which is invertible on the n(n - 1) basis elements g^k x^l with l < n - 1, so the border rank is at least (2n² + n(n - 1))/2. -/

namespace TaftAlgebras.R004592
open OpenTanuki Matrix

variable {F : Type} [Field F] {d r : ℕ}

/-- The rows of the Koszul flattening used by the certificate: `r` selected rows of the first
block and all rows of the other two. -/
def rowsS (ρ : Fin r → Fin d) : Fin r ⊕ (Fin d ⊕ Fin d) → Fin 3 × Fin d :=
  Sum.elim (fun a => (0, ρ a)) (Sum.elim (fun y => (1, y)) (fun y => (2, y)))

/-- The columns: all columns of the pairs `(0, 1)` and `(0, 2)`, and `r` selected columns of the
pair `(1, 2)`. -/
def colsS (σ : Fin r → Fin d) : Fin d ⊕ (Fin d ⊕ Fin r) → (Fin 3 × Fin 3) × Fin d :=
  Sum.elim (fun z => ((0, 1), z)) (Sum.elim (fun z => ((0, 2), z)) (fun a => ((1, 2), σ a)))

/-- The scaled inverse of the selected Koszul block. -/
def BS (N : Fin 3 → Matrix (Fin d) (Fin d) F) (ρ σ : Fin r → Fin d) (W : Matrix (Fin r) (Fin r) F) :
    Matrix (Fin d ⊕ (Fin d ⊕ Fin r)) (Fin r ⊕ (Fin d ⊕ Fin d)) F :=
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

theorem KS_mul_BS (N : Fin 3 → Matrix (Fin d) (Fin d) F) (h0 : N 0 = 1) (ρ σ : Fin r → Fin d)
    (W : Matrix (Fin r) (Fin r) F) (hW : (N 1 * N 2 - N 2 * N 1).submatrix ρ σ * W = 1) :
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
    rw [show ∀ a b c : Matrix (Fin r) (Fin d) F, a + (-b - c) = (a - b) - c from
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
    (ρ σ : Fin r → Fin d) (W : Matrix (Fin r) (Fin r) F)
    (hW : (N 1 * N 2 - N 2 * N 1).submatrix ρ σ * W = 1) :
    2 * d + r ≤ 2 * borderRank (fun u y z => N u y z : Tensor 3 d d F) := by
  let eR : Fin (r + (d + d)) ≃ Fin r ⊕ (Fin d ⊕ Fin d) :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)
  let eC : Fin (r + (d + d)) ≃ Fin d ⊕ (Fin d ⊕ Fin r) :=
    (finCongr (by omega : r + (d + d) = d + (d + r))).trans
      (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm))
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
    (h0 : ∀ y, f (X 0) y = y) (ρ σ : Fin r → Fin d) (W : Matrix (Fin r) (Fin r) F)
    (hW : (Matrix.of (fun y z => b.repr (f (X 1) (b y)) z) *
        Matrix.of (fun y z => b.repr (f (X 2) (b y)) z) -
        Matrix.of (fun y z => b.repr (f (X 2) (b y)) z) *
        Matrix.of (fun y z => b.repr (f (X 1) (b y)) z)).submatrix ρ σ * W = 1) :
    2 * d + r ≤ 2 * bilinearBorderRank f := by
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


open Catalogue

theorem tensor_apply (n : ℕ) (ζ : ℂ) (i j k l m o : Fin n) :
    TaftAlgebras.tensor n ℂ ζ (finProdFinEquiv (i, j)) (finProdFinEquiv (k, l))
      (finProdFinEquiv (m, o)) =
      if ((i : ℕ) + k) % n = m ∧ (j : ℕ) + l = o then ζ ^ ((j : ℕ) * k) else 0 := by
  simp [TaftAlgebras.tensor, HopfQuiverLocal.numbered, HopfQuiverLocal.relTensor]

theorem coeff_basis {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (a y z : Fin (n * n)) :
    (TaftAlgebras.basis n ℂ ζ hζ).repr (taftMultiplication n ℂ ζ hζ
      (TaftAlgebras.basis n ℂ ζ hζ a) (TaftAlgebras.basis n ℂ ζ hζ y)) z =
      TaftAlgebras.tensor n ℂ ζ a y z := by
  show ((StructAlg.basis : Module.Basis (Fin (n * n)) ℂ (StructAlg ℂ (TaftAlgebras.tensor n ℂ ζ))).repr
    (StructAlg.basis a * StructAlg.basis y)) z = _
  rw [StructAlg.basis_repr, StructAlg.basis_mul_basis_apply]

theorem sum_fin_val {n : ℕ} (x : ℕ) (hx : x < n) (G : Fin n → ℂ) :
    ∑ p : Fin n, (if x = (p : ℕ) then G p else 0) = G ⟨x, hx⟩ := by
  rw [Finset.sum_eq_single ⟨x, hx⟩]
  · simp
  · intro p _ hp
    have : ¬ x = (p : ℕ) := fun h => hp (Fin.ext h.symm)
    simp [this]
  · simp

theorem sum_fpf {n : ℕ} (f : Fin (n * n) → ℂ) :
    ∑ a, f a = ∑ i : Fin n, ∑ j : Fin n, f (finProdFinEquiv (i, j)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]

/-- The entries of the commutator of left multiplication by `g` and by `x`. -/
theorem comm_entry (n : ℕ) (hn : 2 ≤ n) (ζ : ℂ) (k l m o : Fin n) :
    (∑ w : Fin (n * n), TaftAlgebras.tensor n ℂ ζ (finProdFinEquiv (⟨1, by omega⟩, ⟨0, by omega⟩))
        (finProdFinEquiv (k, l)) w *
      TaftAlgebras.tensor n ℂ ζ (finProdFinEquiv (⟨0, by omega⟩, ⟨1, by omega⟩)) w
        (finProdFinEquiv (m, o))) -
    (∑ w : Fin (n * n), TaftAlgebras.tensor n ℂ ζ (finProdFinEquiv (⟨0, by omega⟩, ⟨1, by omega⟩))
        (finProdFinEquiv (k, l)) w *
      TaftAlgebras.tensor n ℂ ζ (finProdFinEquiv (⟨1, by omega⟩, ⟨0, by omega⟩)) w
        (finProdFinEquiv (m, o))) =
      if ((k : ℕ) + 1) % n = m ∧ (l : ℕ) + 1 = o then ζ ^ (((k : ℕ) + 1) % n) - ζ ^ (k : ℕ)
        else 0 := by
  have hk := k.isLt
  have hl := l.isLt
  rw [sum_fpf, sum_fpf]
  simp only [tensor_apply, ite_mul, zero_mul, ite_and]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [sum_fin_val _ (Nat.mod_lt _ (by omega)), sum_fin_val _ (by omega : 0 + (l : ℕ) < n),
    sum_fin_val _ (Nat.mod_lt _ (by omega))]
  by_cases hl1 : (l : ℕ) + 1 < n
  · rw [sum_fin_val _ (by omega : 1 + (l : ℕ) < n)]
    simp only [zero_add, pow_zero, one_mul, add_comm 1 (k : ℕ), add_comm 1 (l : ℕ)]
    simp only [Nat.mod_mod, Nat.mod_eq_of_lt hk, add_comm 1 (k : ℕ)]
    split_ifs <;> ring
  · have h0 : ∀ x : Fin n, ¬ (1 + (l : ℕ) = x) := fun x h => by have := x.isLt; omega
    simp only [h0, ite_false, Finset.sum_const_zero, sub_zero]
    have h2 : ¬ ((l : ℕ) + 1 = o) := by have := o.isLt; omega
    have h3 : ¬ (1 + (l : ℕ) = o) := by have := o.isLt; omega
    simp [h2, h3]

theorem main (n : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ n) (h_n : 2 ≤ n) :
    (((n : ℚ) ^ 2) + (((n : ℚ) * ((n : ℚ) - (1 : ℚ))) / (2 : ℚ))) ≤ ((OpenTanuki.bilinearBorderRank (Catalogue.taftMultiplication n ℂ ζ hζ) : ℕ) : ℚ) := by
  classical
  have hn1 : 0 < n - 1 := by omega
  let b := TaftAlgebras.basis n ℂ ζ hζ
  let f := taftMultiplication n ℂ ζ hζ
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let X : Fin 3 → TaftAlgebras n ℂ ζ hζ :=
    ![(show TaftAlgebras n ℂ ζ hζ from TaftAlgebras.one n ℂ), b (finProdFinEquiv (i1, i0)),
      b (finProdFinEquiv (i0, i1))]
  have h0 : ∀ y, f (X 0) y = y := fun y => Catalogue.HopfQuiverLocal.StructAlg.mul_of_isLeftUnit TaftAlgebras.one_isLeftUnit y
  let kl : Fin (n * (n - 1)) → Fin n × Fin (n - 1) := fun a => finProdFinEquiv.symm a
  let ρ : Fin (n * (n - 1)) → Fin (n * n) := fun a =>
    finProdFinEquiv ((kl a).1, ⟨(kl a).2, by have := (kl a).2.isLt; omega⟩)
  let σ : Fin (n * (n - 1)) → Fin (n * n) := fun a =>
    finProdFinEquiv (⟨((kl a).1 + 1) % n, Nat.mod_lt _ (by omega)⟩,
      ⟨(kl a).2 + 1, by have := (kl a).2.isLt; omega⟩)
  let W : Matrix (Fin (n * (n - 1))) (Fin (n * (n - 1))) ℂ := fun a a' =>
    if a = a' then (ζ ^ ((kl a).1 : ℕ) * (ζ - 1))⁻¹ else 0
  have hz : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hz1 : ζ - 1 ≠ 0 := sub_ne_zero.mpr (hζ.ne_one (by omega))
  have hpow : ∀ x : ℕ, ζ ^ (x % n) = ζ ^ x := fun x => by
    conv_rhs => rw [← Nat.mod_add_div x n, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
  have hW : (Matrix.of (fun y z => b.repr (f (b (finProdFinEquiv (i1, i0))) (b y)) z) *
      Matrix.of (fun y z => b.repr (f (b (finProdFinEquiv (i0, i1))) (b y)) z) -
      Matrix.of (fun y z => b.repr (f (b (finProdFinEquiv (i0, i1))) (b y)) z) *
      Matrix.of (fun y z => b.repr (f (b (finProdFinEquiv (i1, i0))) (b y)) z)).submatrix ρ σ * W = 1 := by
    ext a a''
    rw [Matrix.mul_apply, Finset.sum_eq_single a'' (fun a' _ h => by simp [W, h]) (by simp)]
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply]
    simp only [f, b, coeff_basis]
    rw [comm_entry n h_n ζ]
    simp only [W, ite_true]
    by_cases haa : a = a''
    · subst haa
      simp only [and_self, ite_true, hpow, Matrix.one_apply_eq]
      field_simp
      ring
    · have hne : ¬ ((((kl a).1 : ℕ) + 1) % n = (((kl a'').1 : ℕ) + 1) % n ∧
          ((kl a).2 : ℕ) + 1 = ((kl a'').2 : ℕ) + 1) := by
        rintro ⟨h1, h2⟩
        apply haa
        have hk : ((kl a).1 : ℕ) = (kl a'').1 :=
          Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' 1 h1) (kl a).1.isLt (kl a'').1.isLt
        have : kl a = kl a'' := Prod.ext (Fin.ext hk) (Fin.ext (by omega))
        exact finProdFinEquiv.symm.injective this
      simp only [hne, ite_false, zero_mul, Matrix.one_apply_ne haa]
  have hb := koszul_unit_bilinear b f X h0 ρ σ W hW
  have hb' : ((2 * (n * n) + n * (n - 1) : ℕ) : ℚ) ≤ ((2 * OpenTanuki.bilinearBorderRank f : ℕ) : ℚ) := by
    exact_mod_cast hb
  push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hb'
  nlinarith

end TaftAlgebras.R004592