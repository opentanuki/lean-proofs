import Catalogue.JordanAlgebrasUpperTriangularMatrices
import Catalogue.RankHelpers.FiniteInstances
import Mathlib.Data.Rat.Floor
import Catalogue.Properties.JordanAlgebrasUpperTriangularMatrices
import OpenTanuki.Border.Flattening
import OpenTanuki.Border.Transform
import OpenTanuki.Bilinear.Quantities

/-! A degree-one Koszul flattening with the unit: the commutator of the Jordan multiplications by D = diag(0, …, n-1) and by the upper shift J is a quarter of the adjoint action of J on upper triangular matrices, which has rank n(n+1)/2 - n with an explicit unitriangular minor on the matrix units E_{i+1,l} against E_{i,l}, i < l, so the border rank is at least (2d + d - n)/2 for d = n(n+1)/2. -/

namespace JordanAlgebrasUpperTriangularMatrices.R004456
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


open Catalogue Catalogue.JordanAlgebrasUpperTriangularMatrices Catalogue.Properties.JordanAlgebras

/-- The position `(i, j)` of the basis element with index `a`. -/
def P (n : ℕ) (a : Fin (n * (n + 1) / 2)) : ℕ × ℕ := (positions n).getD a (0, 0)

theorem coord_of {n : ℕ} {F : Type} [Field F] [Invertible (2 : F)]
    (x : JordanAlgebrasUpperTriangularMatrices n F) (z : Fin (n * (n + 1) / 2)) :
    x z = coord n F z (embed (fun a => basisMatrix n F a) x) := by
  unfold embed
  have h : coordₗ n F z (∑ a, x a • basisMatrix n F a) = ∑ a, x a * coord n F z (basisMatrix n F a) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul]; rfl
  change x z = coordₗ n F z (∑ a, x a • basisMatrix n F a)
  rw [h]
  simp only [coord_basisMatrix, mul_ite, mul_one, mul_zero]
  symm
  refine (Finset.sum_eq_single z (fun b _ hb => ?_) (by simp)).trans ?_
  · simp only [hb, ite_false]
  · simp only [ite_true]

/-- The element with the coordinates of an upper triangular matrix. -/
def liftM {n : ℕ} {F : Type} [Field F] [Invertible (2 : F)] (M : Matrix (Fin n) (Fin n) F) :
    JordanAlgebrasUpperTriangularMatrices n F :=
  StructAlg.equivFun.symm (fun a => coord n F a M)

theorem embed_liftM {n : ℕ} {F : Type} [Field F] [Invertible (2 : F)] (M : Matrix (Fin n) (Fin n) F)
    (hM : ∀ p q : Fin n, (q : ℕ) < p → M p q = 0) :
    embed (fun a => basisMatrix n F a) (liftM M) = M := by
  unfold embed liftM
  simp only [StructAlg.equivFun_symm_apply]
  exact reconstruct n F M hM

theorem sum_pair_left {n : ℕ} {F : Type} [Field F] (c : ℕ × ℕ) (hc : c.1 < n) (G : ℕ → F) (b : ℕ) :
    ∑ j : Fin n, G j * (if ((j : ℕ), b) = c then 1 else 0) = if b = c.2 then G c.1 else 0 := by
  by_cases hb : b = c.2
  · subst hb
    simp only [ite_true]
    rw [Finset.sum_eq_single ⟨c.1, hc⟩]
    · simp
    · intro j _ hj
      have : ¬ (((j : ℕ), c.2) = c) := fun h => hj (Fin.ext (congrArg Prod.fst h))
      simp [this]
    · simp
  · simp only [hb, ite_false]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : ¬ (((j : ℕ), b) = c) := fun h => hb (congrArg Prod.snd h)
    simp [this]

theorem sum_pair_right {n : ℕ} {F : Type} [Field F] (c : ℕ × ℕ) (hc : c.2 < n) (G : ℕ → F) (b : ℕ) :
    ∑ j : Fin n, (if (b, (j : ℕ)) = c then 1 else 0) * G j = if b = c.1 then G c.2 else 0 := by
  by_cases hb : b = c.1
  · subst hb
    simp only [ite_true]
    rw [Finset.sum_eq_single ⟨c.2, hc⟩]
    · simp
    · intro j _ hj
      have : ¬ ((c.1, (j : ℕ)) = c) := fun h => hj (Fin.ext (congrArg Prod.snd h))
      simp [this]
    · simp
  · simp only [hb, ite_false]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : ¬ ((b, (j : ℕ)) = c) := fun h => hb (congrArg Prod.fst h)
    simp [this]

theorem N_formula {n : ℕ} {F : Type} [Field F] [Invertible (2 : F)] (Mf : ℕ → ℕ → F)
    (hM : ∀ p q : Fin n, (q : ℕ) < p → Mf p q = 0) (y z : Fin (n * (n + 1) / 2)) :
    (JordanAlgebrasUpperTriangularMatrices.basis n F).repr (triangularJordanProduct n F
      (liftM (Matrix.of fun i j : Fin n => Mf i j)) (JordanAlgebrasUpperTriangularMatrices.basis n F y)) z =
      ⅟(2 : F) * ((if (P n z).2 = (P n y).2 then Mf (P n z).1 (P n y).1 else 0) +
        (if (P n z).1 = (P n y).1 then Mf (P n y).2 (P n z).2 else 0)) := by
  show (liftM (Matrix.of fun i j : Fin n => Mf i j) * StructAlg.basis y :
    JordanAlgebrasUpperTriangularMatrices n F) z = _
  rw [coord_of (liftM (Matrix.of fun i j : Fin n => Mf i j) * StructAlg.basis y) z,
    (embed_mul n F).2, embed_basis, embed_liftM _ (fun p q h => by simp [hM p q h])]
  rw [coord_eq]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, basisMatrix, Matrix.of_apply,
    smul_eq_mul]
  have hy := pos_lt n y
  rw [sum_pair_left _ (by omega) (fun j => Mf ((positions n).getD z (0, 0)).1 j),
    sum_pair_right _ hy.2 (fun j => Mf j ((positions n).getD z (0, 0)).2)]
  rfl

theorem P_inj {n : ℕ} {a b : Fin (n * (n + 1) / 2)} (h : P n a = P n b) : a = b := pos_inj n h

theorem P_lt {n : ℕ} (a : Fin (n * (n + 1) / 2)) : (P n a).1 ≤ (P n a).2 ∧ (P n a).2 < n := pos_lt n a

theorem exists_idx {n : ℕ} (i j : ℕ) (h : i ≤ j ∧ j < n) : ∃ a : Fin (n * (n + 1) / 2), P n a = (i, j) := by
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.1 (mem_positions.2 h)
  refine ⟨⟨k, by rw [← length_positions]; exact hk⟩, ?_⟩
  simp only [P]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, hget]
  rfl

/-- `diag(0, 1, …, n - 1)` as a function of the indices. -/
def Df (F : Type) [Field F] (i j : ℕ) : F := if i = j then (i : F) else 0

/-- The upper shift as a function of the indices. -/
def Jf (F : Type) [Field F] (i j : ℕ) : F := if j = i + 1 then 1 else 0

theorem N1_eq {n : ℕ} {F : Type} [Field F] [Invertible (2 : F)] (y z : Fin (n * (n + 1) / 2)) :
    (JordanAlgebrasUpperTriangularMatrices.basis n F).repr (triangularJordanProduct n F
      (liftM (Matrix.of fun i j : Fin n => Df F i j)) (JordanAlgebrasUpperTriangularMatrices.basis n F y)) z =
      if z = y then ⅟(2 : F) * (((P n y).1 : F) + ((P n y).2 : F)) else 0 := by
  rw [N_formula (Df F) (fun p q h => by simp [Df, (Nat.ne_of_lt h).symm])]
  by_cases hzy : z = y
  · subst hzy; simp [Df]
  · have hP : P n z ≠ P n y := fun h => hzy (P_inj h)
    simp only [hzy, ite_false, Df]
    by_cases h1 : (P n z).2 = (P n y).2 <;> by_cases h2 : (P n z).1 = (P n y).1
    · exact absurd (Prod.ext h2 h1) hP
    · have h2' := Ne.symm h2
      simp_all
    · have h1' := Ne.symm h1
      simp_all
    · simp_all

theorem N2_eq {n : ℕ} {F : Type} [Field F] [Invertible (2 : F)] (y z : Fin (n * (n + 1) / 2)) :
    (JordanAlgebrasUpperTriangularMatrices.basis n F).repr (triangularJordanProduct n F
      (liftM (Matrix.of fun i j : Fin n => Jf F i j)) (JordanAlgebrasUpperTriangularMatrices.basis n F y)) z =
      ⅟(2 : F) * ((if (P n z).2 = (P n y).2 ∧ (P n y).1 = (P n z).1 + 1 then 1 else 0) +
        (if (P n z).1 = (P n y).1 ∧ (P n z).2 = (P n y).2 + 1 then 1 else 0)) := by
  rw [N_formula (Jf F) (fun p q h => by simp [Jf]; omega)]
  simp only [Jf, ite_and]

theorem comm_entry {n : ℕ} {F : Type} [Field F] [Invertible (2 : F)] (y z : Fin (n * (n + 1) / 2)) :
    (∑ w, (JordanAlgebrasUpperTriangularMatrices.basis n F).repr (triangularJordanProduct n F
        (liftM (Matrix.of fun i j : Fin n => Df F i j)) (JordanAlgebrasUpperTriangularMatrices.basis n F y)) w *
      (JordanAlgebrasUpperTriangularMatrices.basis n F).repr (triangularJordanProduct n F
        (liftM (Matrix.of fun i j : Fin n => Jf F i j)) (JordanAlgebrasUpperTriangularMatrices.basis n F w)) z) -
    (∑ w, (JordanAlgebrasUpperTriangularMatrices.basis n F).repr (triangularJordanProduct n F
        (liftM (Matrix.of fun i j : Fin n => Jf F i j)) (JordanAlgebrasUpperTriangularMatrices.basis n F y)) w *
      (JordanAlgebrasUpperTriangularMatrices.basis n F).repr (triangularJordanProduct n F
        (liftM (Matrix.of fun i j : Fin n => Df F i j)) (JordanAlgebrasUpperTriangularMatrices.basis n F w)) z) =
      ⅟(2 : F) * ((((P n y).1 : F) + ((P n y).2 : F)) - (((P n z).1 : F) + ((P n z).2 : F))) *
        (JordanAlgebrasUpperTriangularMatrices.basis n F).repr (triangularJordanProduct n F
          (liftM (Matrix.of fun i j : Fin n => Jf F i j)) (JordanAlgebrasUpperTriangularMatrices.basis n F y)) z := by
  simp only [N1_eq, ite_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  ring

theorem sum_iota {n : ℕ} {F : Type} [Field F] (p : {p : Fin n × Fin n // p.1 < p.2})
    (G : {p : Fin n × Fin n // p.1 < p.2} → F) (c1 c2 : F) :
    ∑ p' : {p : Fin n × Fin n // p.1 < p.2}, ((if p = p' then c1 else 0) +
      (if (p'.1.1 : ℕ) = p.1.1 + 1 ∧ (p'.1.2 : ℕ) = p.1.2 + 1 then c2 else 0)) * G p' =
      c1 * G p + (if h : (p.1.2 : ℕ) + 1 < n then
        c2 * G ⟨(⟨p.1.1 + 1, by have := Fin.lt_def.mp p.2; omega⟩, ⟨p.1.2 + 1, h⟩),
          Fin.lt_def.mpr (by have := Fin.lt_def.mp p.2; show (p.1.1 : ℕ) + 1 < p.1.2 + 1; omega)⟩ else 0) := by
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  congr 1
  · rw [Finset.sum_ite_eq]; simp
  · split_ifs with h
    · rw [Finset.sum_eq_single ⟨(⟨p.1.1 + 1, by have := Fin.lt_def.mp p.2; omega⟩, ⟨p.1.2 + 1, h⟩),
        Fin.lt_def.mpr (by have := Fin.lt_def.mp p.2; show (p.1.1 : ℕ) + 1 < p.1.2 + 1; omega)⟩]
      · simp
      · intro q _ hq
        have : ¬ ((q.1.1 : ℕ) = p.1.1 + 1 ∧ (q.1.2 : ℕ) = p.1.2 + 1) := by
          rintro ⟨h1, h2⟩
          exact hq (Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2)))
        simp [this]
      · simp
    · refine Finset.sum_eq_zero fun q _ => ?_
      have : ¬ ((q.1.1 : ℕ) = p.1.1 + 1 ∧ (q.1.2 : ℕ) = p.1.2 + 1) := by
        rintro ⟨_, h2⟩; have := q.1.2.isLt; omega
      simp [this]

theorem border_bound (n : ℕ) {F : Type} [Field F] [Invertible (2 : F)] :
    2 * (n * (n + 1) / 2) + n * (n - 1) / 2 ≤
      2 * OpenTanuki.bilinearBorderRank (triangularJordanProduct n F) := by
  classical
  let b := JordanAlgebrasUpperTriangularMatrices.basis n F
  let f := triangularJordanProduct n F
  obtain ⟨e, he⟩ := @IsUnital.isUnital _ _ (JordanAlgebrasUpperTriangularMatrices.isUnital n F)
  let X : Fin 3 → JordanAlgebrasUpperTriangularMatrices n F :=
    ![e, liftM (Matrix.of fun i j : Fin n => Df F i j), liftM (Matrix.of fun i j : Fin n => Jf F i j)]
  have h0 : ∀ y, f (X 0) y = y := fun y => (he y).1
  have hι : Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n * (n - 1) / 2 := by
    rw [Fintype.card_subtype, card_lt_pairs]
  let idx : (i j : ℕ) → i ≤ j ∧ j < n → Fin (n * (n + 1) / 2) :=
    fun i j h => Classical.choose (exists_idx i j h)
  have hidx : ∀ i j h, P n (idx i j h) = (i, j) := fun i j h => Classical.choose_spec (exists_idx i j h)
  let ρ : {p : Fin n × Fin n // p.1 < p.2} → Fin (n * (n + 1) / 2) := fun p =>
    idx (p.1.1 + 1) p.1.2 ⟨Fin.lt_def.mp p.2, p.1.2.isLt⟩
  let σ : {p : Fin n × Fin n // p.1 < p.2} → Fin (n * (n + 1) / 2) := fun p =>
    idx p.1.1 p.1.2 ⟨(Fin.lt_def.mp p.2).le, p.1.2.isLt⟩
  let W : Matrix {p : Fin n × Fin n // p.1 < p.2} {p : Fin n × Fin n // p.1 < p.2} F :=
    fun p' p'' => (2 * 2 : F) * (if (p''.1.2 : ℕ) + p'.1.1 = p'.1.2 + p''.1.1 ∧
      (p'.1.1 : ℕ) ≤ p''.1.1 then 1 else 0)
  have h2 : (⅟(2 : F)) * 2 = 1 := invOf_mul_self 2
  have hW : (Matrix.of (fun y z => b.repr (f (liftM (Matrix.of fun i j : Fin n => Df F i j)) (b y)) z) *
      Matrix.of (fun y z => b.repr (f (liftM (Matrix.of fun i j : Fin n => Jf F i j)) (b y)) z) -
      Matrix.of (fun y z => b.repr (f (liftM (Matrix.of fun i j : Fin n => Jf F i j)) (b y)) z) *
      Matrix.of (fun y z => b.repr (f (liftM (Matrix.of fun i j : Fin n => Df F i j)) (b y)) z)).submatrix
        ρ σ * W = 1 := by
    ext p p''
    rw [Matrix.mul_apply]
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply]
    have key : ∀ p' : {p : Fin n × Fin n // p.1 < p.2},
        (∑ w, b.repr (f (liftM (Matrix.of fun i j : Fin n => Df F i j)) (b (ρ p))) w *
            b.repr (f (liftM (Matrix.of fun i j : Fin n => Jf F i j)) (b w)) (σ p')) -
          (∑ w, b.repr (f (liftM (Matrix.of fun i j : Fin n => Jf F i j)) (b (ρ p))) w *
            b.repr (f (liftM (Matrix.of fun i j : Fin n => Df F i j)) (b w)) (σ p')) =
        (if p = p' then ⅟(2 : F) * ⅟2 else 0) +
          (if (p'.1.1 : ℕ) = p.1.1 + 1 ∧ (p'.1.2 : ℕ) = p.1.2 + 1 then -(⅟(2 : F) * ⅟2) else 0) := by
      intro p'
      have hρ : P n (ρ p) = ((p.1.1 : ℕ) + 1, (p.1.2 : ℕ)) :=
        hidx _ _ ⟨Fin.lt_def.mp p.2, p.1.2.isLt⟩
      have hσ : P n (σ p') = ((p'.1.1 : ℕ), (p'.1.2 : ℕ)) :=
        hidx _ _ ⟨(Fin.lt_def.mp p'.2).le, p'.1.2.isLt⟩
      simp only [f, b]
      rw [comm_entry, N2_eq, hρ, hσ]
      have hpp : p = p' ↔ (p.1.1 : ℕ) = p'.1.1 ∧ (p.1.2 : ℕ) = p'.1.2 := by
        constructor
        · rintro rfl; exact ⟨rfl, rfl⟩
        · rintro ⟨h1, h2⟩; exact Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))
      simp only [hpp]
      split_ifs <;> try (first | (exfalso; omega) | (simp only [add_zero, mul_zero]; done))
      · obtain ⟨e1, e2⟩ : (p.1.1 : ℕ) = p'.1.1 ∧ (p.1.2 : ℕ) = p'.1.2 := by assumption
        rw [← e1, ← e2]; push_cast; ring
      · obtain ⟨e1, e2⟩ : (p'.1.1 : ℕ) = p.1.1 + 1 ∧ (p'.1.2 : ℕ) = p.1.2 + 1 := by assumption
        rw [e1, e2]; push_cast; ring
    rw [Finset.sum_congr rfl fun p' _ => by rw [key p'], sum_iota p (fun p' => W p' p'')]
    have h4 : ⅟(2 : F) * ⅟2 * (2 * 2) = 1 := by
      calc ⅟(2 : F) * ⅟2 * (2 * 2) = (⅟2 * 2) * (⅟2 * 2) := by ring
        _ = 1 := by rw [h2, one_mul]
    have hpp : p = p'' ↔ (p.1.1 : ℕ) = p''.1.1 ∧ (p.1.2 : ℕ) = p''.1.2 := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩; exact Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))
    have hlt := Fin.lt_def.mp p.2
    have hlt'' := Fin.lt_def.mp p''.2
    have hn1 := p.1.2.isLt
    have hn2 := p''.1.2.isLt
    simp only [W]
    rw [Matrix.one_apply]
    simp only [hpp]
    split_ifs <;> first
      | (exfalso; omega)
      | (simp only [mul_zero, add_zero]; done)
      | linear_combination h4
      | linear_combination
  have hb := koszul_unit_bilinear b f X h0 ρ σ W hW
  rw [hι] at hb
  exact hb

theorem value_le (n : ℕ) (h_n : 2 ≤ n) (B : ℕ) (hb : 2 * (n * (n + 1) / 2) + n * (n - 1) / 2 ≤ 2 * B) :
    ((((n : ℚ) * ((n : ℚ) + (1 : ℚ))) / (2 : ℚ)) + ((⌈(((((n : ℚ) * ((n : ℚ) + (1 : ℚ))) / (2 : ℚ)) - (n : ℚ)) / (2 : ℚ))⌉ : ℤ) : ℚ)) ≤ (B : ℚ) := by
  have hD : ((n * (n + 1) / 2 : ℕ) : ℚ) = (n : ℚ) * ((n : ℚ) + 1) / 2 := by
    rw [Nat.cast_div (Nat.even_mul_succ_self n).two_dvd (by norm_num)]; push_cast; ring
  have hR : ((n * (n - 1) / 2 : ℕ) : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
    rw [Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num), Nat.cast_mul,
      Nat.cast_sub (by omega)]; push_cast; ring
  have hb' : (2 * ((n * (n + 1) / 2 : ℕ) : ℚ) + ((n * (n - 1) / 2 : ℕ) : ℚ)) ≤ 2 * (B : ℚ) := by
    exact_mod_cast hb
  rw [hD, hR] at hb'
  have hceil : ⌈((((n : ℚ) * ((n : ℚ) + 1)) / 2) - (n : ℚ)) / 2⌉ ≤
      (B : ℤ) - ((n * (n + 1) / 2 : ℕ) : ℤ) := by
    rw [Int.ceil_le, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, hD]
    linarith
  have hc := (Int.cast_le (R := ℚ)).mpr hceil
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, hD] at hc
  linarith

theorem main (n : ℕ) (F : Type) [Field F] [CharZero F] [Invertible (2 : F)] (h_n : 2 ≤ n) :
    ((((n : ℚ) * ((n : ℚ) + (1 : ℚ))) / (2 : ℚ)) + ((⌈(((((n : ℚ) * ((n : ℚ) + (1 : ℚ))) / (2 : ℚ)) - (n : ℚ)) / (2 : ℚ))⌉ : ℤ) : ℚ)) ≤ ((OpenTanuki.bilinearRank (Catalogue.triangularJordanProduct n F) : ℕ) : ℚ) := by
  exact value_le n h_n _ ((border_bound n).trans
    (Nat.mul_le_mul_left 2 (bilinearBorderRank_le_bilinearRank _)))

end JordanAlgebrasUpperTriangularMatrices.R004456