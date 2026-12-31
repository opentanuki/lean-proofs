import Catalogue.Maps.ToeplitzPlusHankelMatrixVectorProduct
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Border.Flattening
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Basic.Complex.Basic
import OpenTanuki.Border.Degeneration
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Vandermonde

/-! The Toeplitz-plus-Hankel matrix-vector product of size `n ≥ 2` over `ℂ` has border rank `4n - 4`.
The Toeplitz part, `∑_j t_{i-j} v_j`, has rank `2n - 1`: its entries are coefficients of a product
of polynomials, computed by evaluation at `2n - 1` nodes and interpolation. The Hankel part,
`∑_j h_{i+j} v_j` with `i + j ≥ 2`, has a degeneration of length `2n - 3`: with the weights `i + j - 2`
on `h_{i+j}`, `n - 1 - j` on `v_j`, and `i + n - 1` on the output `i`, the products of the evaluations
of `v` and of the interpolation forms at `2n - 3` nonzero nodes agree with it on and below the face.
For the lower bound, the coordinates of `M` ordered as `t_{-1}, t_0, t_1`, then the Hankel coordinates,
then the remaining Toeplitz coordinates, paired with suitable positions `(j, i)`, give an upper
triangular submatrix with unit diagonal in the first flattening. -/

namespace MatrixAlgebras.R000178
open OpenTanuki Catalogue Polynomial

/-- The variable `t` in the field of rational functions over `F`. -/
noncomputable def tF (F : Type*) [Field F] : FractionRing F[X] := algebraMap F[X] _ X

theorem tF_ne_zero (F : Type*) [Field F] : tF F ≠ 0 := by
  intro h
  exact X_ne_zero (IsFractionRing.injective F[X] (FractionRing F[X]) (h.trans (map_zero _).symm))

theorem algebraMap_C_eq (F : Type*) [Field F] (c : F) :
    algebraMap F[X] (FractionRing F[X]) (Polynomial.C c) = algebraMap F (FractionRing F[X]) c := by
  rw [IsScalarTower.algebraMap_apply F F[X] (FractionRing F[X]), Polynomial.algebraMap_eq]

/-- A weighted degeneration. Let `M := ∑ t, A t ⊗ B t ⊗ C t` have rank at most `r`, and let
`w₁, w₂, w₃` be weights on the three index sets such that `M` vanishes where `w₁ i + w₂ j < w₃ o` and
equals `T` where `w₁ i + w₂ j = w₃ o`. If `T` vanishes off that face, then `T` has a polynomial
degeneration of length `r`. -/
theorem hpd_of_weightedF {m n k r : ℕ} (F : Type*) [Field F] (T : Tensor m n k F)
    (A : Fin r → Fin m → F) (B : Fin r → Fin n → F) (C : Fin r → Fin k → F)
    (w₁ : Fin m → ℕ) (w₂ : Fin n → ℕ) (w₃ : Fin k → ℕ)
    (hlow : ∀ i j o, w₁ i + w₂ j < w₃ o → ∑ t, A t i * B t j * C t o = 0)
    (heq : ∀ i j o, w₁ i + w₂ j = w₃ o → ∑ t, A t i * B t j * C t o = T i j o)
    (hT : ∀ i j o, w₁ i + w₂ j ≠ w₃ o → T i j o = 0) :
    HasPolynomialDegeneration T r := by
  classical
  have hτ := tF_ne_zero F
  let M : Tensor m n k F := fun i j o => ∑ t, A t i * B t j * C t o
  let Q : Tensor m n k F[X] := fun i j o =>
    if w₃ o ≤ w₁ i + w₂ j then Polynomial.C (M i j o) * X ^ (w₁ i + w₂ j - w₃ o) else 0
  refine ⟨Q, fun i j o => ?_, ⟨?_⟩⟩
  · simp only [Q]
    split_ifs with h
    · rw [eval_mul, eval_C, eval_pow, eval_X]
      rcases Nat.lt_or_eq_of_le h with h' | h'
      · rw [zero_pow (by omega), mul_zero, hT i j o (by omega)]
      · rw [h', Nat.sub_self, pow_zero, mul_one]
        exact heq i j o h'.symm
    · rw [eval_zero, hT i j o (by omega)]
  · exact
    { a := fun t i => algebraMap F (FractionRing F[X]) (A t i) * tF F ^ w₁ i
      b := fun t j => algebraMap F (FractionRing F[X]) (B t j) * tF F ^ w₂ j
      c := fun t o => algebraMap F (FractionRing F[X]) (C t o) * (tF F ^ w₃ o)⁻¹
      coefficients := fun i j o => by
        have hsum : ∑ t, algebraMap F (FractionRing F[X]) (A t i) * tF F ^ w₁ i *
            (algebraMap F (FractionRing F[X]) (B t j) * tF F ^ w₂ j) *
            (algebraMap F (FractionRing F[X]) (C t o) * (tF F ^ w₃ o)⁻¹) =
            algebraMap F (FractionRing F[X]) (M i j o) *
              (tF F ^ (w₁ i + w₂ j) * (tF F ^ w₃ o)⁻¹) := by
          simp only [M, map_sum, map_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [pow_add]
          ring
        rw [hsum]
        simp only [Q]
        split_ifs with h
        · rw [map_mul, map_pow, algebraMap_C_eq, ← pow_sub₀ _ hτ h]
          rfl
        · rw [show M i j o = 0 from hlow i j o (by omega), map_zero]
          simp }


theorem hpd_add {m n k r s : ℕ} {F : Type*} [Field F] {T T' : Tensor m n k F}
    (h : HasPolynomialDegeneration T r) (h' : HasPolynomialDegeneration T' s) :
    HasPolynomialDegeneration (T + T') (r + s) := by
  obtain ⟨Q, hQ, ⟨d⟩⟩ := h
  obtain ⟨Q', hQ', ⟨d'⟩⟩ := h'
  refine ⟨Q + Q', fun i j o => by simp [hQ, hQ'], ⟨?_⟩⟩
  have e : (fun i j o => algebraMap F[X] (FractionRing F[X]) ((Q + Q') i j o)) =
      (fun i j o => algebraMap F[X] (FractionRing F[X]) (Q i j o)) +
        (fun i j o => algebraMap F[X] (FractionRing F[X]) (Q' i j o)) := by
    funext i j o
    simp
  rw [e]
  exact d.append d'

theorem vand_inv (F : Type*) [Field F] {N : ℕ} (v : Fin N → F) (hv : Function.Injective v) :
    ∃ Cv : Matrix (Fin N) (Fin N) F,
      ∀ e' e : Fin N, ∑ l, Cv e' l * v l ^ (e : ℕ) = if e' = e then 1 else 0 := by
  have hdet : IsUnit (Matrix.vandermonde v).det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hv)
  refine ⟨(Matrix.vandermonde v)⁻¹, fun e' e => ?_⟩
  have h := congrFun (congrFun (Matrix.nonsing_inv_mul _ hdet) e') e
  rw [Matrix.mul_apply] at h
  simpa [Matrix.vandermonde_apply, Matrix.one_apply] using h


/-- The coefficient tensor: `M_s v_j` enters the entry `i` when `s = i + n - 1 - j` (Toeplitz part)
or `s = 2n - 3 + i + j` with `i + j ≥ 2` (Hankel part). -/
def T0 (n : ℕ) : Tensor (4 * n - 4) n n ℂ := fun s j i =>
  (if (s : ℕ) = i + (n - 1) - j then 1 else 0) +
    (if 2 ≤ (i : ℕ) + j ∧ (s : ℕ) = 2 * n - 3 + i + j then 1 else 0)

theorem tensor_eq (n : ℕ) (hn : 2 ≤ n) : bilinearTensor (Pi.basisFun ℂ (Fin (4 * n - 4)))
    (Pi.basisFun ℂ (Fin n)) (Pi.basisFun ℂ (Fin n)) (toeplitzPlusHankelMatrixVectorProduct ℂ n hn) =
    T0 n := by
  funext s j i
  simp only [bilinearTensor, Pi.basisFun_apply, Pi.basisFun_repr, toeplitzPlusHankelMatrixVectorProduct,
    LinearMap.mk₂_apply, T0]
  rw [Finset.sum_eq_single j]
  · simp only [Pi.single_apply, ↓reduceIte, mul_one, Fin.ext_iff]
    split_ifs <;> first | rfl | (exfalso; omega)
  · intro j' _ hj
    simp [Pi.single_apply, hj]
  · simp

/-- The row of the `r`-th coordinate in the triangular order: the Toeplitz coordinates `n - 2, n - 1, n`,
then the Hankel coordinates, then the other Toeplitz coordinates. -/
def rowN (n r : ℕ) : ℕ :=
  if r < 3 then n - 2 + r else if r < 2 * n then 2 * n - 1 + (r - 3)
  else if r - 2 * n < n - 2 then r - 2 * n else r - 2 * n + 3

/-- The input index `j` of the chosen position of the `r`-th coordinate. -/
def colJ (n r : ℕ) : ℕ :=
  if r < 3 then (if r = 0 then 1 else 0) else if r < 2 * n then (r - 1) / 2
  else if r - 2 * n < n - 2 then n - 1 - (r - 2 * n) else 0

/-- The output index `i` of the chosen position of the `r`-th coordinate. -/
def colI (n r : ℕ) : ℕ :=
  if r < 3 then (if r = 2 then 1 else 0) else if r < 2 * n then (r - 1) - (r - 1) / 2
  else if r - 2 * n < n - 2 then 0 else r - 2 * n + 4 - n

theorem rowN_lt (n : ℕ) (hn : 2 ≤ n) (r : Fin (4 * n - 4)) : rowN n r < 4 * n - 4 := by
  have := r.isLt; unfold rowN; split_ifs <;> omega
theorem colJ_lt (n : ℕ) (hn : 2 ≤ n) (r : Fin (4 * n - 4)) : colJ n r < n := by
  have := r.isLt; unfold colJ; split_ifs <;> omega
theorem colI_lt (n : ℕ) (hn : 2 ≤ n) (r : Fin (4 * n - 4)) : colI n r < n := by
  have := r.isLt; unfold colI; split_ifs <;> omega

theorem off (n r c : ℕ) (hn : 2 ≤ n) (hr : r < 4 * n - 4) (hcr : c < r) :
    rowN n r ≠ colI n c + (n - 1) - colJ n c ∧
      ¬(2 ≤ colI n c + colJ n c ∧ rowN n r = 2 * n - 3 + colI n c + colJ n c) := by
  unfold rowN colJ colI
  split_ifs <;> omega

theorem diag (n r : ℕ) (hn : 2 ≤ n) (hr : r < 4 * n - 4) :
    (rowN n r = colI n r + (n - 1) - colJ n r ∧
      ¬(2 ≤ colI n r + colJ n r ∧ rowN n r = 2 * n - 3 + colI n r + colJ n r)) ∨
    (rowN n r ≠ colI n r + (n - 1) - colJ n r ∧
      (2 ≤ colI n r + colJ n r ∧ rowN n r = 2 * n - 3 + colI n r + colJ n r)) := by
  unfold rowN colJ colI
  split_ifs <;> omega

theorem lower (n : ℕ) (hn : 2 ≤ n) : 4 * n - 4 ≤ borderRank (T0 n) := by
  have hM : ∀ r c : Fin (4 * n - 4), ((NaturalFlattening.flatFirst.toFun (T0 n)).submatrix
      (fun r : Fin (4 * n - 4) => (⟨rowN n r, rowN_lt n hn r⟩ : Fin (4 * n - 4)))
      (fun c : Fin (4 * n - 4) => ((⟨colJ n c, colJ_lt n hn c⟩ : Fin n), (⟨colI n c, colI_lt n hn c⟩ : Fin n)))) r c =
      T0 n ⟨rowN n r, rowN_lt n hn r⟩ ⟨colJ n c, colJ_lt n hn c⟩ ⟨colI n c, colI_lt n hn c⟩ := by
    intro r c
    simp [NaturalFlattening.flatFirst, Tensor.flatFirst]
  have h := NaturalFlattening.flatFirst.le_borderRank_of_det_ne_zero (T0 n) (q := 4 * n - 4)
    (fun r : Fin (4 * n - 4) => (⟨rowN n r, rowN_lt n hn r⟩ : Fin (4 * n - 4)))
    (fun c : Fin (4 * n - 4) => ((⟨colJ n c, colJ_lt n hn c⟩ : Fin n), (⟨colI n c, colI_lt n hn c⟩ : Fin n))) (by
      rw [Matrix.det_of_isUpperTriangular]
      · refine Finset.prod_ne_zero_iff.mpr fun r _ => ?_
        rw [hM]
        simp only [T0]
        rcases diag n r hn r.isLt with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]
          norm_num
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
          norm_num
      · intro r c hcr
        rw [hM]
        simp only [T0]
        obtain ⟨h1, h2⟩ := off n r c hn r.isLt hcr
        rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]
        norm_num)
  simpa using h

/-- The Toeplitz part. -/
def Tt (n : ℕ) : Tensor (4 * n - 4) n n ℂ := fun s j i => if (s : ℕ) = i + (n - 1) - j then 1 else 0

/-- The Hankel part. -/
def Th (n : ℕ) : Tensor (4 * n - 4) n n ℂ := fun s j i =>
  if 2 ≤ (i : ℕ) + j ∧ (s : ℕ) = 2 * n - 3 + i + j then 1 else 0

theorem tt_hpd (n : ℕ) (hn : 2 ≤ n) : HasPolynomialDegeneration (Tt n) (2 * n - 1) := by
  have hv : Function.Injective (fun l : Fin (2 * n - 1) => ((l : ℕ) : ℂ)) := by
    intro a b h
    simp only [Nat.cast_inj] at h
    exact Fin.ext h
  obtain ⟨Cv, hCv⟩ := vand_inv ℂ _ hv
  refine HasPolynomialDegeneration.of_decomposition
    { a := fun l s => if h : (s : ℕ) < 2 * n - 1 then Cv ⟨s, h⟩ l else 0
      b := fun l j => ((l : ℕ) : ℂ) ^ (n - 1 - (j : ℕ))
      c := fun l i => ((l : ℕ) : ℂ) ^ (i : ℕ)
      coefficients := fun s j i => ?_ }
  by_cases hs : (s : ℕ) < 2 * n - 1
  · simp only [hs, ↓reduceDIte]
    have hlt : (i : ℕ) + (n - 1) - j < 2 * n - 1 := by have := i.isLt; have := j.isLt; omega
    have e : ∀ l : Fin (2 * n - 1), Cv ⟨s, hs⟩ l * ((l : ℕ) : ℂ) ^ (n - 1 - (j : ℕ)) *
        ((l : ℕ) : ℂ) ^ (i : ℕ) = Cv ⟨s, hs⟩ l * ((l : ℕ) : ℂ) ^ ((⟨(i : ℕ) + (n - 1) - j, hlt⟩ : Fin _) : ℕ) := by
      intro l
      rw [mul_assoc, ← pow_add]
      congr 2
      simp only
      have := j.isLt
      omega
    simp only [e, Tt]
    have h := hCv ⟨s, hs⟩ ⟨(i : ℕ) + (n - 1) - j, hlt⟩
    simp only [Fin.ext_iff] at h
    exact h.symm
  · simp only [hs, ↓reduceDIte, zero_mul, Finset.sum_const_zero, Tt]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by have := i.isLt; have := j.isLt; omega))]

theorem th_hpd (n : ℕ) (hn : 2 ≤ n) : HasPolynomialDegeneration (Th n) (2 * n - 3) := by
  have hv : Function.Injective (fun l : Fin (2 * n - 3) => ((l : ℕ) : ℂ) + 1) := by
    intro a b h
    simp only [add_left_inj, Nat.cast_inj] at h
    exact Fin.ext h
  have hy : ∀ l : Fin (2 * n - 3), ((l : ℕ) : ℂ) + 1 ≠ 0 := fun l => Nat.cast_add_one_ne_zero _
  obtain ⟨Cv, hCv⟩ := vand_inv ℂ _ hv
  have key : ∀ (e' : Fin (2 * n - 3)) (i j : ℕ) (hij : 2 ≤ i + j) (hlt : i + j - 2 < 2 * n - 3),
      ∑ l, Cv e' l / (((l : ℕ) : ℂ) + 1) ^ 2 * (((l : ℕ) : ℂ) + 1) ^ j * (((l : ℕ) : ℂ) + 1) ^ i =
        if e' = ⟨i + j - 2, hlt⟩ then 1 else 0 := by
    intro e' i j hij hlt
    rw [← hCv e' ⟨i + j - 2, hlt⟩]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h2 : i = (i + j - 2) + 2 - j := by omega
    have hyl := hy l
    simp only
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hyl), mul_assoc, mul_assoc,
      ← pow_add, ← pow_add]
    congr 2
    omega
  refine hpd_of_weightedF ℂ _
    (fun l s => if h : 2 * n - 1 ≤ (s : ℕ) then
      Cv ⟨(s : ℕ) - (2 * n - 1), by have := s.isLt; omega⟩ l / (((l : ℕ) : ℂ) + 1) ^ 2 else 0)
    (fun l j => (((l : ℕ) : ℂ) + 1) ^ (j : ℕ)) (fun l i => (((l : ℕ) : ℂ) + 1) ^ (i : ℕ))
    (fun s => if 2 * n - 1 ≤ (s : ℕ) then (s : ℕ) - (2 * n - 1) + 2 else 0)
    (fun j => n - 1 - (j : ℕ)) (fun i => (i : ℕ) + (n - 1)) ?_ ?_ ?_
  · intro s j i h
    by_cases hs : 2 * n - 1 ≤ (s : ℕ)
    · simp only [hs, ↓reduceIte] at h
      simp only [hs, ↓reduceDIte]
      have := j.isLt
      have := i.isLt
      rw [key _ i j (by omega) (by omega), ite_eq_right_of_eq_false _ _ (eq_false (by
        intro h'; simp only [Fin.ext_iff] at h'; omega))]
    · simp [hs]
  · intro s j i h
    by_cases hs : 2 * n - 1 ≤ (s : ℕ)
    · simp only [hs, ↓reduceIte] at h
      simp only [hs, ↓reduceDIte]
      have := j.isLt
      have := i.isLt
      have := s.isLt
      rw [key _ i j (by omega) (by omega), ite_eq_left_of_eq_true _ _ (eq_true (by
        simp only [Fin.ext_iff]; omega))]
      simp only [Th]
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    · simp only [hs, ↓reduceIte] at h
      simp only [hs, ↓reduceDIte, zero_mul, Finset.sum_const_zero, Th]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  · intro s j i h
    simp only [Th]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by
      intro h'
      apply h
      have := j.isLt
      split_ifs <;> omega))]

theorem upper (n : ℕ) (hn : 2 ≤ n) : borderRank (T0 n) ≤ 4 * n - 4 := by
  have h := hpd_add (tt_hpd n hn) (th_hpd n hn)
  have e : Tt n + Th n = T0 n := by
    funext s j i
    simp [Tt, Th, T0]
  rw [e] at h
  exact h.borderRank_le.trans (by omega)

theorem main (n : ℕ) (hn : 2 ≤ n) :
    OpenTanuki.bilinearBorderRank (Catalogue.toeplitzPlusHankelMatrixVectorProduct ℂ n hn) = (4 * n - 4) := by
  rw [bilinearBorderRank_eq (Pi.basisFun ℂ (Fin (4 * n - 4))) (Pi.basisFun ℂ (Fin n))
    (Pi.basisFun ℂ (Fin n)), tensor_eq n hn]
  exact le_antisymm (upper n hn) (lower n hn)

end MatrixAlgebras.R000178