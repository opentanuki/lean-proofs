import Catalogue.IncidenceAlgebrasPreorders
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Rat.Floor
import Catalogue.RankHelpers.IncidenceAlgebrasPreorders
import OpenTanuki.Border.Flattening
import OpenTanuki.Border.Transform

/-! A degree-one Koszul flattening with the unit: restricting the first factor to the identity, the indicator X1 of the subsets containing 1, and the element X2 adding 1 to a subset, the commutator of the left multiplications is left multiplication by X2, which is an identity minor on the 3^(n-1) basis elements e_{S,T} with 1 ∈ S, so the border rank is at least (2·3^n + 3^(n-1))/2. -/

namespace IncidenceAlgebrasPreorders.R004348
open OpenTanuki Matrix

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


open Catalogue Catalogue.IncidenceAlgebrasPreorders OpenTanuki.Phase1.IncidenceAlgebrasPreorders

/-- The incidence algebra of the Boolean lattice. -/
abbrev BL (n : ℕ) := IncidenceAlgebrasPreorders (2 ^ n) (subsetRel n) (subsetRel_refl n)
  (subsetRel_trans n) ℂ

/-- Its basis of matrix units. -/
noncomputable abbrev bB (n : ℕ) := IncidenceAlgebrasPreorders.basis (2 ^ n) (subsetRel n)
  (subsetRel_refl n) (subsetRel_trans n) ℂ

/-- The pair `(S, T)` of the basis element with index `k`. -/
abbrev pr (n : ℕ) (k : Fin (pairs (2 ^ n) (subsetRel n)).length) : Fin (2 ^ n) × Fin (2 ^ n) :=
  (pairs (2 ^ n) (subsetRel n)).get k

theorem repr_apply (n : ℕ) (x : BL n) (k : Fin (pairs (2 ^ n) (subsetRel n)).length) :
    (bB n).repr x k = (x : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (pr n k).1 (pr n k).2 := by
  simp only [bB, IncidenceAlgebrasPreorders.basis, Module.Basis.ofEquivFun_repr_apply]
  rfl

theorem mul_single_apply' {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (k l i j : Fin m) :
    (M * (Matrix.single k l (1 : ℂ) : Matrix (Fin m) (Fin m) ℂ)) i j = if l = j then M i k else 0 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.single_apply, mul_ite, mul_one, mul_zero]
  by_cases h : l = j
  · subst h; simp
  · simp [h]

theorem coeff_mul (n : ℕ) (X : BL n) (y z : Fin (pairs (2 ^ n) (subsetRel n)).length) :
    (bB n).repr (X * bB n y) z =
      if (pr n y).2 = (pr n z).2 then (X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (pr n z).1 (pr n y).1
        else 0 := by
  rw [repr_apply, Subalgebra.coe_mul, basis_apply, mul_single_apply']

theorem pr_inj (n : ℕ) {a b : Fin (pairs (2 ^ n) (subsetRel n)).length} (h : pr n a = pr n b) : a = b :=
  (nodup_pairs).get_inj_iff.mp h

/-- The binary digits of a subset. -/
abbrev dg {n : ℕ} (S : Fin (2 ^ n)) : Fin n → Fin 2 := finFunctionFinEquiv.symm S

/-- The diagonal element marking the subsets that contain the element `i0`. -/
def X1 (n : ℕ) (i0 : Fin n) : BL n :=
  ⟨Matrix.diagonal fun S => if dg S i0 = 1 then 1 else 0, fun i _ hij =>
    Matrix.diagonal_apply_ne _ (fun h => hij (h ▸ subsetRel_refl n i))⟩

/-- The element adding `i0` to a subset not containing it. -/
def X2 (n : ℕ) (i0 : Fin n) : BL n :=
  ⟨Matrix.of fun S T => if dg S i0 = 0 ∧ dg T = Function.update (dg S) i0 1 then 1 else 0,
    fun S T hST => by
      simp only [Matrix.of_apply]
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exfalso
      apply hST
      rw [subsetRel_iff]
      intro i
      show dg S i ≤ dg T i
      rw [h2]
      by_cases hi : i = i0
      · subst hi; rw [Function.update_self, h1]; exact Fin.zero_le _
      · rw [Function.update_of_ne hi]⟩

theorem N1_eq (n : ℕ) (i0 : Fin n) (y z : Fin (pairs (2 ^ n) (subsetRel n)).length) :
    (bB n).repr (X1 n i0 * bB n y) z = if z = y then (if dg (pr n y).1 i0 = 1 then 1 else 0) else 0 := by
  rw [coeff_mul]
  simp only [X1, Matrix.diagonal_apply]
  by_cases hzy : z = y
  · subst hzy; simp
  · simp only [hzy, ite_false]
    by_cases h1 : (pr n y).2 = (pr n z).2
    · have h2 : (pr n z).1 ≠ (pr n y).1 := fun h => hzy (pr_inj n (Prod.ext h h1.symm))
      simp only [h1, h2, ite_true, ite_false]
    · simp only [h1, ite_false]

theorem N2_eq (n : ℕ) (i0 : Fin n) (y z : Fin (pairs (2 ^ n) (subsetRel n)).length) :
    (bB n).repr (X2 n i0 * bB n y) z = if (pr n y).2 = (pr n z).2 ∧ dg (pr n z).1 i0 = 0 ∧
      dg (pr n y).1 = Function.update (dg (pr n z).1) i0 1 then 1 else 0 := by
  rw [coeff_mul]
  simp only [X2, Matrix.of_apply, ite_and]

theorem comm_entry (n : ℕ) (i0 : Fin n) (y z : Fin (pairs (2 ^ n) (subsetRel n)).length) :
    (∑ w, (bB n).repr (X1 n i0 * bB n y) w * (bB n).repr (X2 n i0 * bB n w) z) -
      (∑ w, (bB n).repr (X2 n i0 * bB n y) w * (bB n).repr (X1 n i0 * bB n w) z) =
      ((if dg (pr n y).1 i0 = 1 then 1 else 0) - (if dg (pr n z).1 i0 = 1 then 1 else 0)) *
        (bB n).repr (X2 n i0 * bB n y) z := by
  simp only [N1_eq, ite_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  split_ifs <;> ring

theorem pr_pairIndex (n : ℕ) {S T : Fin (2 ^ n)} (h : subsetRel n S T) : pr n (pairIndex h) = (S, T) := by
  have := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (mem_pairs.mpr h))
  simp only [pr, pairIndex, List.get_eq_getElem]
  exact this

theorem border_bound (k : ℕ) :
    2 * 3 ^ (k + 1) + 3 ^ k ≤
      2 * OpenTanuki.bilinearBorderRank (booleanLatticeIncidenceMultiplication (k + 1) ℂ) := by
  classical
  let B := bB (k + 1)
  let f := booleanLatticeIncidenceMultiplication (k + 1) ℂ
  let X : Fin 3 → BL (k + 1) := ![1, X1 (k + 1) 0, X2 (k + 1) 0]
  have h0 : ∀ y, f (X 0) y = y := fun y => one_mul y
  have hι : Fintype.card (Fin k → {q : Fin 2 × Fin 2 // q.1 ≤ q.2}) = 3 ^ k := by
    rw [Fintype.card_fun, OpenTanuki.Phase1.IncidenceAlgebrasPreorders.card_le_pairs, Fintype.card_fin]
  let f1 : (Fin k → {q : Fin 2 × Fin 2 // q.1 ≤ q.2}) → (Fin (k + 1) → Fin 2) :=
    fun t => Fin.cons 1 (fun i => (t i).1.1)
  let g1 : (Fin k → {q : Fin 2 × Fin 2 // q.1 ≤ q.2}) → (Fin (k + 1) → Fin 2) :=
    fun t => Fin.cons 1 (fun i => (t i).1.2)
  let f0 : (Fin k → {q : Fin 2 × Fin 2 // q.1 ≤ q.2}) → (Fin (k + 1) → Fin 2) :=
    fun t => Fin.cons 0 (fun i => (t i).1.1)
  have hrel : ∀ t, subsetRel (k + 1) (finFunctionFinEquiv (f1 t)) (finFunctionFinEquiv (g1 t)) := by
    intro t
    rw [subsetRel_iff]
    intro i
    simp only [Equiv.symm_apply_apply]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [f1, g1]
    · simpa [f1, g1] using (t j).2
  have hrel0 : ∀ t, subsetRel (k + 1) (finFunctionFinEquiv (f0 t)) (finFunctionFinEquiv (g1 t)) := by
    intro t
    rw [subsetRel_iff]
    intro i
    simp only [Equiv.symm_apply_apply]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [f0, g1]
    · simpa [f0, g1] using (t j).2
  let ρ : (Fin k → {q : Fin 2 × Fin 2 // q.1 ≤ q.2}) → Fin (pairs (2 ^ (k + 1)) (subsetRel (k + 1))).length :=
    fun t => pairIndex (hrel t)
  let σ : (Fin k → {q : Fin 2 × Fin 2 // q.1 ≤ q.2}) → Fin (pairs (2 ^ (k + 1)) (subsetRel (k + 1))).length :=
    fun t => pairIndex (hrel0 t)
  have hW : (Matrix.of (fun y z => B.repr (f (X1 (k + 1) 0) (B y)) z) *
      Matrix.of (fun y z => B.repr (f (X2 (k + 1) 0) (B y)) z) -
      Matrix.of (fun y z => B.repr (f (X2 (k + 1) 0) (B y)) z) *
      Matrix.of (fun y z => B.repr (f (X1 (k + 1) 0) (B y)) z)).submatrix ρ σ * 1 = 1 := by
    rw [Matrix.mul_one]
    ext t t'
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply]
    show (∑ w, (bB (k + 1)).repr (X1 (k + 1) 0 * bB (k + 1) (ρ t)) w *
        (bB (k + 1)).repr (X2 (k + 1) 0 * bB (k + 1) w) (σ t')) -
      (∑ w, (bB (k + 1)).repr (X2 (k + 1) 0 * bB (k + 1) (ρ t)) w *
        (bB (k + 1)).repr (X1 (k + 1) 0 * bB (k + 1) w) (σ t')) = _
    rw [comm_entry, N2_eq, pr_pairIndex, pr_pairIndex]
    simp only [dg, Equiv.symm_apply_apply, f1, f0, g1, Fin.cons_zero, ite_true]
    have h01 : ¬ ((0 : Fin 2) = 1) := by decide
    simp only [h01, ite_false, sub_zero, one_mul, Fin.update_cons_zero, EmbeddingLike.apply_eq_iff_eq,
      true_and]
    by_cases htt : t = t'
    · subst htt; simp
    · have hne : ¬ ((Fin.cons (1 : Fin 2) (fun i => (t i).1.2) : Fin (k + 1) → Fin 2) =
            (Fin.cons (1 : Fin 2) (fun i => (t' i).1.2) : Fin (k + 1) → Fin 2) ∧
          (Fin.cons (1 : Fin 2) (fun i => (t i).1.1) : Fin (k + 1) → Fin 2) =
            (Fin.cons (1 : Fin 2) (fun i => (t' i).1.1) : Fin (k + 1) → Fin 2)) := by
        rintro ⟨h1, h2⟩
        apply htt
        funext i
        have e1 := congrFun h1 i.succ
        have e2 := congrFun h2 i.succ
        simp only [Fin.cons_succ] at e1 e2
        exact Subtype.ext (Prod.ext e2 e1)
      simp only [hne, ite_false, Matrix.one_apply_ne htt]
  have hb := koszul_unit_bilinear B f X h0 ρ σ 1 hW
  rw [hι, length_pairs_subsetRel] at hb
  exact hb

theorem main (n : ℕ) (h_n : 2 ≤ n) :
    (((3 : ℚ) ^ n) + ((⌈(((3 : ℚ) ^ (n - 1)) / (2 : ℚ))⌉ : ℤ) : ℚ)) ≤ ((OpenTanuki.bilinearBorderRank (Catalogue.booleanLatticeIncidenceMultiplication n ℂ) : ℕ) : ℚ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hb := border_bound k
  rw [Nat.add_sub_cancel]
  have hb' : ((2 * 3 ^ (k + 1) + 3 ^ k : ℕ) : ℚ) ≤
      ((2 * OpenTanuki.bilinearBorderRank (booleanLatticeIncidenceMultiplication (k + 1) ℂ) : ℕ) : ℚ) := by
    exact_mod_cast hb
  push_cast at hb'
  have hceil : ⌈((3 : ℚ) ^ k) / 2⌉ ≤
      ((OpenTanuki.bilinearBorderRank (booleanLatticeIncidenceMultiplication (k + 1) ℂ) : ℕ) : ℤ) -
        ((3 ^ (k + 1) : ℕ) : ℤ) := by
    rw [Int.ceil_le, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    push_cast
    linarith
  have hc := (Int.cast_le (R := ℚ)).mpr hceil
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at hc
  push_cast at hc
  linarith

end IncidenceAlgebrasPreorders.R004348