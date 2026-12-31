import Catalogue.UpperTriangularMatrixAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Rat.Floor
import Catalogue.RankHelpers.MatrixCoordinates
import OpenTanuki.Border.Flattening
import OpenTanuki.Border.Transform

/-! A degree-one Koszul flattening with a unit: restricting the first factor to the identity, D = diag(0, …, n-1) and the upper shift J, the commutator of left multiplication by D and by J is left multiplication by J up to sign, which has rank d - n with an identity minor, so the border rank is at least (2d + d - n)/2 for d = n(n+1)/2. -/

namespace UpperTriangularMatrixAlgebras.R003789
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


open Catalogue OpenTanuki.Phase1 UpperTriangularMatrixAlgebras

theorem mul_single_apply' {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (k l i j : Fin n) :
    (M * (Matrix.single k l (1 : ℂ) : Matrix (Fin n) (Fin n) ℂ)) i j = if l = j then M i k else 0 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.single_apply, mul_ite, mul_one, mul_zero]
  by_cases h : l = j
  · subst h; simp
  · simp [h]

/-- The diagonal matrix `diag(0, 1, …, n - 1)` as an upper triangular matrix. -/
def Xd (n : ℕ) : UpperTriangularMatrixAlgebras n ℂ :=
  ⟨Matrix.diagonal fun i => ((i : ℕ) : ℂ), Matrix.mem_blockTriangularSubalgebra.mpr fun _ _ h =>
    Matrix.diagonal_apply_ne _ (ne_of_lt h).symm⟩

/-- The upper shift `∑ E_{i, i+1}` as an upper triangular matrix. -/
def Xs (n : ℕ) : UpperTriangularMatrixAlgebras n ℂ :=
  ⟨Matrix.of fun i j => if (j : ℕ) = i + 1 then 1 else 0,
    Matrix.mem_blockTriangularSubalgebra.mpr fun i j h => by
      have : ¬ ((j : ℕ) = i + 1) := by have := Fin.lt_def.mp h; simp at this; omega
      simp [this]⟩

theorem coeff_mul {n : ℕ} (X : UpperTriangularMatrixAlgebras n ℂ) (k l i j : Fin n) (hkl : k ≤ l)
    (hij : i ≤ j) :
    (basis n ℂ).repr (X * basis n ℂ (upperCoord n k l hkl)) (upperCoord n i j hij) =
      if l = j then (X : Matrix (Fin n) (Fin n) ℂ) i k else 0 := by
  rw [basis_repr, Subalgebra.coe_mul, basis_apply, mul_single_apply']

theorem N1_apply {n : ℕ} (k l p q : Fin n) (hkl : k ≤ l) (hpq : p ≤ q) :
    (basis n ℂ).repr (Xd n * basis n ℂ (upperCoord n k l hkl)) (upperCoord n p q hpq) =
      if l = q ∧ p = k then ((k : ℕ) : ℂ) else 0 := by
  rw [coeff_mul]
  simp only [Xd, Matrix.diagonal_apply]
  by_cases h1 : l = q <;> by_cases h2 : p = k <;> simp [h1, h2]

theorem N2_apply {n : ℕ} (k l p q : Fin n) (hkl : k ≤ l) (hpq : p ≤ q) :
    (basis n ℂ).repr (Xs n * basis n ℂ (upperCoord n k l hkl)) (upperCoord n p q hpq) =
      if l = q ∧ (k : ℕ) = p + 1 then 1 else 0 := by
  rw [coeff_mul]
  simp only [Xs, Matrix.of_apply]
  by_cases h1 : l = q <;> by_cases h2 : (k : ℕ) = p + 1 <;> simp [h1, h2]

theorem N1_ne {n : ℕ} (k l : Fin n) (hkl : k ≤ l) (w : Fin (n * (n + 1) / 2))
    (hw : w ≠ upperCoord n k l hkl) :
    (basis n ℂ).repr (Xd n * basis n ℂ (upperCoord n k l hkl)) w = 0 := by
  obtain ⟨p, q, hpq, rfl⟩ := exists_upperCoord w
  rw [N1_apply]
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    subst h1 h2
    exact absurd rfl hw
  · rfl

theorem N2_ne {n : ℕ} (k l i : Fin n) (hkl : k ≤ l) (hil : i ≤ l) (hki : (k : ℕ) = i + 1)
    (w : Fin (n * (n + 1) / 2)) (hw : w ≠ upperCoord n i l hil) :
    (basis n ℂ).repr (Xs n * basis n ℂ (upperCoord n k l hkl)) w = 0 := by
  obtain ⟨p, q, hpq, rfl⟩ := exists_upperCoord w
  rw [N2_apply]
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    subst h1
    have : p = i := Fin.ext (by omega)
    subst this
    exact absurd rfl hw
  · rfl

theorem main (n : ℕ) (h_n : 6 ≤ n) :
    ((((n : ℚ) * ((n : ℚ) + (1 : ℚ))) / (2 : ℚ)) + ((⌈(((((n : ℚ) * ((n : ℚ) + (1 : ℚ))) / (2 : ℚ)) - (n : ℚ)) / (2 : ℚ))⌉ : ℤ) : ℚ)) ≤ ((OpenTanuki.bilinearBorderRank (Catalogue.upperTriangularMatrixMultiplication n ℂ) : ℕ) : ℚ) := by
  classical
  choose si sj sh hs using exists_strictCoord (n := n)
  have hlt : ∀ a, (si a : ℕ) < sj a := fun a => Fin.lt_def.mp (sh a)
  let k1 : Fin (n * (n - 1) / 2) → Fin n := fun a => ⟨si a + 1, by have := (sj a).isLt; have := hlt a; omega⟩
  have hk1 : ∀ a, k1 a ≤ sj a := fun a => Fin.le_def.mpr (by have := hlt a; simp [k1]; omega)
  let ρ : Fin (n * (n - 1) / 2) → Fin (n * (n + 1) / 2) := fun a => upperCoord n (k1 a) (sj a) (hk1 a)
  let σ : Fin (n * (n - 1) / 2) → Fin (n * (n + 1) / 2) := fun a => upperCoord n (si a) (sj a) (sh a).le
  let f := upperTriangularMatrixMultiplication n ℂ
  have hC : (Matrix.of (fun y z => (basis n ℂ).repr (f (Xd n) (basis n ℂ y)) z) *
      Matrix.of (fun y z => (basis n ℂ).repr (f (Xs n) (basis n ℂ y)) z) -
      Matrix.of (fun y z => (basis n ℂ).repr (f (Xs n) (basis n ℂ y)) z) *
      Matrix.of (fun y z => (basis n ℂ).repr (f (Xd n) (basis n ℂ y)) z)).submatrix ρ σ * 1 = 1 := by
    rw [Matrix.mul_one]
    ext a a'
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (ρ a) (fun w _ hw => by
        show (basis n ℂ).repr (Xd n * basis n ℂ (ρ a)) w * _ = 0
        rw [N1_ne _ _ _ w hw, zero_mul]) (by simp),
      Finset.sum_eq_single (σ a) (fun w _ hw => by
        show (basis n ℂ).repr (Xs n * basis n ℂ (ρ a)) w * _ = 0
        rw [N2_ne (k1 a) (sj a) (si a) (hk1 a) (sh a).le (by simp [k1]) w hw, zero_mul]) (by simp)]
    show (basis n ℂ).repr (Xd n * basis n ℂ (ρ a)) (ρ a) *
        (basis n ℂ).repr (Xs n * basis n ℂ (ρ a)) (σ a') -
      (basis n ℂ).repr (Xs n * basis n ℂ (ρ a)) (σ a) *
        (basis n ℂ).repr (Xd n * basis n ℂ (σ a)) (σ a') = _
    simp only [ρ, σ, N1_apply, N2_apply]
    by_cases haa : a = a'
    · subst haa
      simp [k1]
    · have hne : ¬ (sj a = sj a' ∧ (si a : ℕ) + 1 = si a' + 1) := by
        rintro ⟨h1, h2⟩
        apply haa
        rw [← hs a, ← hs a']
        exact strictCoord_congr (Fin.ext (by omega)) h1 _ _
      have hne' : ¬ (sj a = sj a' ∧ si a' = si a) := by
        rintro ⟨h1, h2⟩
        exact hne ⟨h1, by rw [h2]⟩
      simp only [k1, hne', hne, ite_false, mul_zero, sub_zero]
      exact (Matrix.one_apply_ne haa).symm
  have hb := koszul_unit_bilinear (basis n ℂ) f ![1, Xd n, Xs n] (fun y => one_mul y) ρ σ 1 hC
  have hD : ((n * (n + 1) / 2 : ℕ) : ℚ) = (n : ℚ) * ((n : ℚ) + 1) / 2 := by
    rw [Nat.cast_div (Nat.even_mul_succ_self n).two_dvd (by norm_num)]; push_cast; ring
  have hR : ((n * (n - 1) / 2 : ℕ) : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
    rw [Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num), Nat.cast_mul,
      Nat.cast_sub (by omega)]; push_cast; ring
  have hb' : (2 * ((n * (n + 1) / 2 : ℕ) : ℚ) + ((n * (n - 1) / 2 : ℕ) : ℚ)) ≤
      2 * ((OpenTanuki.bilinearBorderRank f : ℕ) : ℚ) := by exact_mod_cast hb
  rw [hD, hR] at hb'
  have hceil : ⌈((((n : ℚ) * ((n : ℚ) + 1)) / 2) - (n : ℚ)) / 2⌉ ≤
      ((OpenTanuki.bilinearBorderRank f : ℕ) : ℤ) - ((n * (n + 1) / 2 : ℕ) : ℤ) := by
    rw [Int.ceil_le, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, hD]
    linarith
  have hc := (Int.cast_le (R := ℚ)).mpr hceil
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, hD] at hc
  linarith

end UpperTriangularMatrixAlgebras.R003789