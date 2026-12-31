import Catalogue.JordanAlgebrasFullMatrices
import Catalogue.RankHelpers.FiniteInstances
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Rat.Floor
import Catalogue.Properties.JordanAlgebrasFullMatrices
import OpenTanuki.Border.Flattening
import OpenTanuki.Border.Transform
import OpenTanuki.Bilinear.Quantities

/-! A degree-one Koszul flattening with the unit: for the Jordan product, the commutator of the multiplications by D = diag(0, …, n-1) and by the upper shift J is a quarter of the adjoint action of J, which has rank n² - n with an explicit unitriangular minor on the matrix units E_kl with k ≥ 1, so the border rank is at least (2n² + n² - n)/2. -/

namespace JordanAlgebrasFullMatrices.R004577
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

theorem sum_fpf' {n m : ℕ} {F : Type*} [AddCommMonoid F] (f : Fin (n * m) → F) :
    ∑ a, f a = ∑ i : Fin n, ∑ j : Fin m, f (finProdFinEquiv (i, j)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]

theorem single_mul_single_apply {n : ℕ} {F : Type} [Field F] (s t k l p q : Fin n) :
    (Matrix.single s t (1 : F) * Matrix.single k l (1 : F) : Matrix (Fin n) (Fin n) F) p q =
      if t = k ∧ s = p ∧ l = q then 1 else 0 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.single_apply, ite_and, mul_ite, mul_one, mul_zero]
  by_cases h1 : s = p <;> by_cases h2 : l = q <;> by_cases h3 : t = k <;> simp [h1, h2, h3]

/-- The element of `M_n(F)^+` with the entries of a matrix as coordinates. -/
def elemOf {n : ℕ} {F : Type} [Field F] [Invertible (2 : F)] (M : Matrix (Fin n) (Fin n) F) :
    JordanAlgebrasFullMatrices n F :=
  fun a => M (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2

theorem coeff_elemOf {n : ℕ} {F : Type} [Field F] [Invertible (2 : F)]
    (M : Matrix (Fin n) (Fin n) F) (k l p q : Fin n) :
    (JordanAlgebrasFullMatrices.basis n F).repr (matrixJordanProduct n F (elemOf M)
      (JordanAlgebrasFullMatrices.basis n F (finProdFinEquiv (k, l)))) (finProdFinEquiv (p, q)) =
      ⅟(2 : F) * (M p k * (if l = q then 1 else 0) + (if p = k then 1 else 0) * M l q) := by
  show (elemOf M * StructAlg.basis (finProdFinEquiv (k, l)) :
    JordanAlgebrasFullMatrices n F) (finProdFinEquiv (p, q)) = _
  rw [StructAlg.mul_apply]
  simp only [StructAlg.basis_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  rw [sum_fpf']
  simp only [JordanAlgebrasFullMatrices.tensor, JordanAlgebrasFullMatrices.coord,
    JordanAlgebrasFullMatrices.basisMatrix, elemOf, Equiv.symm_apply_apply, Matrix.smul_apply,
    Matrix.add_apply, smul_eq_mul, single_mul_single_apply]
  simp only [mul_add, add_mul, Finset.sum_add_distrib, ite_and, ite_mul, one_mul, zero_mul, mul_ite,
    mul_zero]
  simp [Finset.sum_ite_eq, eq_comm]

/-- The diagonal matrix `diag(0, 1, …, n - 1)`. -/
def Dm (n : ℕ) (F : Type) [Field F] : Matrix (Fin n) (Fin n) F := Matrix.diagonal fun i => ((i : ℕ) : F)

/-- The upper shift `∑ E_{i, i+1}`. -/
def Jm (n : ℕ) (F : Type) [Field F] : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => if (j : ℕ) = i + 1 then 1 else 0

theorem N1_eq {n : ℕ} {F : Type} [Field F] [Invertible (2 : F)] (k l p q : Fin n) :
    (JordanAlgebrasFullMatrices.basis n F).repr (matrixJordanProduct n F (elemOf (Dm n F))
      (JordanAlgebrasFullMatrices.basis n F (finProdFinEquiv (k, l)))) (finProdFinEquiv (p, q)) =
      if p = k ∧ l = q then ⅟(2 : F) * (((k : ℕ) : F) + ((l : ℕ) : F)) else 0 := by
  rw [coeff_elemOf]
  simp only [Dm, Matrix.diagonal_apply]
  by_cases h1 : p = k <;> by_cases h2 : l = q
  · subst h1 h2; simp
  all_goals simp [h1, h2]

theorem N2_eq {n : ℕ} {F : Type} [Field F] [Invertible (2 : F)] (k l p q : Fin n) :
    (JordanAlgebrasFullMatrices.basis n F).repr (matrixJordanProduct n F (elemOf (Jm n F))
      (JordanAlgebrasFullMatrices.basis n F (finProdFinEquiv (k, l)))) (finProdFinEquiv (p, q)) =
      ⅟(2 : F) * ((if (k : ℕ) = p + 1 ∧ l = q then 1 else 0) +
        (if p = k ∧ (q : ℕ) = l + 1 then 1 else 0)) := by
  rw [coeff_elemOf]
  simp only [Jm, Matrix.of_apply]
  congr 1
  simp only [ite_and, ite_mul, one_mul, zero_mul]

theorem comm_entry {n : ℕ} {F : Type} [Field F] [Invertible (2 : F)] (k l p q : Fin n) :
    (∑ w : Fin (n * n),
      (JordanAlgebrasFullMatrices.basis n F).repr (matrixJordanProduct n F (elemOf (Dm n F))
        (JordanAlgebrasFullMatrices.basis n F (finProdFinEquiv (k, l)))) w *
      (JordanAlgebrasFullMatrices.basis n F).repr (matrixJordanProduct n F (elemOf (Jm n F))
        (JordanAlgebrasFullMatrices.basis n F w)) (finProdFinEquiv (p, q))) -
    (∑ w : Fin (n * n),
      (JordanAlgebrasFullMatrices.basis n F).repr (matrixJordanProduct n F (elemOf (Jm n F))
        (JordanAlgebrasFullMatrices.basis n F (finProdFinEquiv (k, l)))) w *
      (JordanAlgebrasFullMatrices.basis n F).repr (matrixJordanProduct n F (elemOf (Dm n F))
        (JordanAlgebrasFullMatrices.basis n F w)) (finProdFinEquiv (p, q))) =
      ⅟(2 : F) * ((((k : ℕ) : F) + ((l : ℕ) : F)) - (((p : ℕ) : F) + ((q : ℕ) : F))) *
        ((JordanAlgebrasFullMatrices.basis n F).repr (matrixJordanProduct n F (elemOf (Jm n F))
          (JordanAlgebrasFullMatrices.basis n F (finProdFinEquiv (k, l)))) (finProdFinEquiv (p, q))) := by
  rw [sum_fpf', sum_fpf']
  simp only [N1_eq]
  rw [Finset.sum_eq_single k, Finset.sum_eq_single l, Finset.sum_eq_single p, Finset.sum_eq_single q]
  · simp only [and_self, ite_true]; ring
  all_goals first
    | (intro b _ hb; simp [hb, Ne.symm hb])
    | simp

theorem sum_two {F : Type} [Field F] {n m : ℕ} (i : Fin n) (l : Fin m) (G : Fin n → Fin m → F)
    (c1 c2 : F) :
    ∑ i' : Fin n, ∑ l' : Fin m, ((if i = i' ∧ l = l' then c1 else 0) +
      (if (i' : ℕ) = i + 1 ∧ (l' : ℕ) = l + 1 then c2 else 0)) * G i' l' =
      c1 * G i l + (if h : (i : ℕ) + 1 < n ∧ (l : ℕ) + 1 < m then c2 * G ⟨i + 1, h.1⟩ ⟨l + 1, h.2⟩
        else 0) := by
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  congr 1
  · rw [Finset.sum_eq_single i, Finset.sum_eq_single l]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
    · intro b _ hb
      refine Finset.sum_eq_zero fun t _ => ?_
      simp [Ne.symm hb]
    · simp
  · split_ifs with h
    · rw [Finset.sum_eq_single ⟨i + 1, h.1⟩, Finset.sum_eq_single ⟨l + 1, h.2⟩]
      · simp
      · intro b _ hb
        have : ¬ ((b : ℕ) = l + 1) := fun e => hb (Fin.ext e)
        simp [this]
      · simp
      · intro b _ hb
        have : ¬ ((b : ℕ) = i + 1) := fun e => hb (Fin.ext e)
        refine Finset.sum_eq_zero fun t _ => ?_
        simp [this]
      · simp
    · refine Finset.sum_eq_zero fun i' _ => Finset.sum_eq_zero fun l' _ => ?_
      have : ¬ ((i' : ℕ) = i + 1 ∧ (l' : ℕ) = l + 1) := by
        rintro ⟨h1, h2⟩; exact h ⟨by have := i'.isLt; omega, by have := l'.isLt; omega⟩
      simp [this]

theorem border_bound (n : ℕ) {F : Type} [Field F] [Invertible (2 : F)] (h_n : 2 ≤ n) :
    2 * (n * n) + (n - 1) * n ≤ 2 * OpenTanuki.bilinearBorderRank (matrixJordanProduct n F) := by
  classical
  let b := JordanAlgebrasFullMatrices.basis n F
  let f := matrixJordanProduct n F
  obtain ⟨e, he⟩ := @IsUnital.isUnital _ _ (JordanAlgebrasFullMatrices.isUnital n F)
  let X : Fin 3 → JordanAlgebrasFullMatrices n F := ![e, elemOf (Dm n F), elemOf (Jm n F)]
  have h0 : ∀ y, f (X 0) y = y := fun y => (he y).1
  let il : Fin ((n - 1) * n) → Fin (n - 1) × Fin n := fun a => finProdFinEquiv.symm a
  let ρ : Fin ((n - 1) * n) → Fin (n * n) := fun a =>
    finProdFinEquiv (⟨(il a).1 + 1, by have := (il a).1.isLt; omega⟩, (il a).2)
  let σ : Fin ((n - 1) * n) → Fin (n * n) := fun a =>
    finProdFinEquiv (⟨(il a).1, by have := (il a).1.isLt; omega⟩, (il a).2)
  let W : Matrix (Fin ((n - 1) * n)) (Fin ((n - 1) * n)) F := fun a' a'' =>
    (2 * 2 : F) * (if ((il a'').2 : ℕ) + (il a').1 = (il a').2 + (il a'').1 ∧
      ((il a').1 : ℕ) ≤ (il a'').1 then 1 else 0)
  have h2 : (⅟(2 : F)) * 2 = 1 := invOf_mul_self 2
  have hW : (Matrix.of (fun y z => b.repr (f (elemOf (Dm n F)) (b y)) z) *
      Matrix.of (fun y z => b.repr (f (elemOf (Jm n F)) (b y)) z) -
      Matrix.of (fun y z => b.repr (f (elemOf (Jm n F)) (b y)) z) *
      Matrix.of (fun y z => b.repr (f (elemOf (Dm n F)) (b y)) z)).submatrix ρ σ * W = 1 := by
    ext a a''
    rw [Matrix.mul_apply, sum_fpf']
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply]
    have key : ∀ (i' : Fin (n - 1)) (l' : Fin n),
        (∑ w, b.repr (f (elemOf (Dm n F)) (b (ρ a))) w *
            b.repr (f (elemOf (Jm n F)) (b w)) (σ (finProdFinEquiv (i', l')))) -
          (∑ w, b.repr (f (elemOf (Jm n F)) (b (ρ a))) w *
            b.repr (f (elemOf (Dm n F)) (b w)) (σ (finProdFinEquiv (i', l')))) =
        (if (il a).1 = i' ∧ (il a).2 = l' then ⅟(2 : F) * ⅟2 else 0) +
          (if (i' : ℕ) = (il a).1 + 1 ∧ (l' : ℕ) = (il a).2 + 1 then -(⅟(2 : F) * ⅟2) else 0) := by
      intro i' l'
      have hσ : σ (finProdFinEquiv (i', l')) =
          finProdFinEquiv (⟨i', by have := i'.isLt; omega⟩, l') := by
        simp only [σ, il, Equiv.symm_apply_apply]
      rw [hσ]
      simp only [ρ, f, b]
      rw [comm_entry, N2_eq]
      simp only [Fin.ext_iff]
      split_ifs <;> try (first | (exfalso; omega) | (simp only [add_zero, mul_zero]; done))
      · obtain ⟨e1, e2⟩ : ((il a).1 : ℕ) = i' ∧ ((il a).2 : ℕ) = l' := by assumption
        rw [← e1, ← e2]; push_cast; ring
      · obtain ⟨e1, e2⟩ : (i' : ℕ) = (il a).1 + 1 ∧ (l' : ℕ) = (il a).2 + 1 := by assumption
        rw [e1, e2]; push_cast; ring
    rw [Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun l' _ => by rw [key i' l'],
      sum_two (il a).1 (il a).2 (fun i' l' => W (finProdFinEquiv (i', l')) a'')]
    have hI := (il a).1.isLt
    have hI'' := (il a'').1.isLt
    have ha : a = a'' ↔ ((il a).1 : ℕ) = (il a'').1 ∧ ((il a).2 : ℕ) = (il a'').2 := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩
        exact finProdFinEquiv.symm.injective (Prod.ext (Fin.ext h1) (Fin.ext h2))
    simp only [W, il, Equiv.symm_apply_apply]
    rw [Matrix.one_apply]
    have h4 : ⅟(2 : F) * ⅟2 * (2 * 2) = 1 := by
      calc ⅟(2 : F) * ⅟2 * (2 * 2) = (⅟2 * 2) * (⅟2 * 2) := by ring
        _ = 1 := by rw [h2, one_mul]
    have hL'' := (il a'').2.isLt
    have hL := (il a).2.isLt
    simp only [il] at ha hI hI'' hL'' hL
    simp only [ha]
    generalize ((finProdFinEquiv.symm a).1 : ℕ) = I at *
    generalize ((finProdFinEquiv.symm a).2 : ℕ) = L at *
    generalize ((finProdFinEquiv.symm a'').1 : ℕ) = I'' at *
    generalize ((finProdFinEquiv.symm a'').2 : ℕ) = L'' at *
    split_ifs <;> first
      | (exfalso; omega)
      | (simp only [mul_zero, add_zero]; done)
      | linear_combination h4
      | linear_combination
  have hb := koszul_unit_bilinear b f X h0 ρ σ W hW
  have : (n - 1) * n = (n - 1) * n := rfl
  omega

theorem main (n : ℕ) [Invertible (2 : ℂ)] (h_n : 2 ≤ n) :
    (((n : ℚ) ^ 2) + (((n : ℚ) * ((n : ℚ) - (1 : ℚ))) / (2 : ℚ))) ≤ ((OpenTanuki.bilinearRank (Catalogue.matrixJordanProduct n ℂ) : ℕ) : ℚ) := by
  have hb := (border_bound n (F := ℂ) h_n).trans
    (Nat.mul_le_mul_left 2 (bilinearBorderRank_le_bilinearRank _))
  have hb' : ((2 * (n * n) + (n - 1) * n : ℕ) : ℚ) ≤
      ((2 * OpenTanuki.bilinearRank (matrixJordanProduct n ℂ) : ℕ) : ℚ) := by exact_mod_cast hb
  push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hb'
  nlinarith

end JordanAlgebrasFullMatrices.R004577