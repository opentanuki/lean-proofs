import Catalogue.MatrixAlgebrasOverTruncatedPolynomialRings
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Border.Degeneration
import OpenTanuki.Algebra.Structure
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Field

/-! Over the complex numbers, multiplication of `2 × 2` matrices over `ℂ[t]/(t²)` has border rank at
most `14`. In the basis `t^k E_ij` the structure tensor is the Kronecker product of the tensor of
`2 × 2` matrix multiplication with that of `ℂ[t]/(t²)`. Strassen's seven products give the first
factor. For the second, the two products `x_0 y_0 (1 - λ^{-1} t)` and
`(x_0 + λ x_1)(y_0 + λ y_1) λ^{-1} t`, from the nodes `0` and `1`, sum to the product in `ℂ[t]/(t²)`
plus `λ x_1 y_1 t`. With the weight `k` on `t^k E_ij` in all three factors, the fourteen products of
the two decompositions vanish below the face `k + l = m` and agree with the structure tensor on it,
which is a degeneration of length `14`. -/

namespace MatrixAlgebrasOverTruncatedPolynomialRings.R003463
open OpenTanuki Catalogue Polynomial

/-- The variable `t` in the field of rational functions over `F`. -/
noncomputable def tF (F : Type*) [Field F] : FractionRing F[X] := algebraMap F[X] _ X

theorem tF_ne_zero (F : Type*) [Field F] : tF F ≠ 0 := by
  intro h
  exact X_ne_zero (IsFractionRing.injective F[X] (FractionRing F[X]) (h.trans (map_zero _).symm))

theorem algebraMap_C_eq (F : Type*) [Field F] (c : F) :
    algebraMap F[X] (FractionRing F[X]) (Polynomial.C c) = algebraMap F (FractionRing F[X]) c := by
  rw [IsScalarTower.algebraMap_apply F F[X] (FractionRing F[X]), Polynomial.algebraMap_eq]

/-- A weighted degeneration. Let `M := ∑ t, A t ⊗ B t ⊗ C t` be an integer tensor of rank at most
`r`, and let `w₁, w₂, w₃` be weights on the three index sets such that `M` vanishes where
`w₁ i + w₂ j < w₃ o` and equals `D T` where `w₁ i + w₂ j = w₃ o`. If `T` vanishes off that face,
then `T` has border rank at most `r` over every field in which `D` is nonzero. -/
theorem borderRank_le_of_weighted {m n k r : ℕ} (F : Type*) [Field F] (T : Tensor m n k ℤ)
    (A : Fin r → Fin m → ℤ) (B : Fin r → Fin n → ℤ) (C : Fin r → Fin k → ℤ) (D : ℤ)
    (w₁ : Fin m → ℕ) (w₂ : Fin n → ℕ) (w₃ : Fin k → ℕ)
    (hlow : ∀ i j o, w₁ i + w₂ j < w₃ o → ∑ t, A t i * B t j * C t o = 0)
    (heq : ∀ i j o, w₁ i + w₂ j = w₃ o → ∑ t, A t i * B t j * C t o = D * T i j o)
    (hT : ∀ i j o, w₁ i + w₂ j ≠ w₃ o → T i j o = 0) (hD : (D : F) ≠ 0) :
    borderRank (fun i j o => (T i j o : F)) ≤ r := by
  classical
  have hτ := tF_ne_zero F
  let M : Tensor m n k ℤ := fun i j o => ∑ t, A t i * B t j * C t o
  let Q : Tensor m n k F[X] := fun i j o =>
    if w₃ o ≤ w₁ i + w₂ j then Polynomial.C ((M i j o : F) / D) * X ^ (w₁ i + w₂ j - w₃ o) else 0
  refine HasPolynomialDegeneration.borderRank_le ⟨Q, fun i j o => ?_, ⟨?_⟩⟩
  · simp only [Q]
    split_ifs with h
    · rw [eval_mul, eval_C, eval_pow, eval_X]
      rcases Nat.lt_or_eq_of_le h with h' | h'
      · rw [zero_pow (by omega), mul_zero, hT i j o (by omega), Int.cast_zero]
      · rw [h', Nat.sub_self, pow_zero, mul_one, show M i j o = D * T i j o from heq i j o h'.symm,
          Int.cast_mul, mul_div_cancel_left₀ _ hD]
    · rw [eval_zero, hT i j o (by omega), Int.cast_zero]
  · exact
    { a := fun t i => (A t i : FractionRing F[X]) * tF F ^ w₁ i
      b := fun t j => (B t j : FractionRing F[X]) * tF F ^ w₂ j
      c := fun t o => (C t o : FractionRing F[X]) / D * (tF F ^ w₃ o)⁻¹
      coefficients := fun i j o => by
        have hsum : ∑ t, (A t i : FractionRing F[X]) * tF F ^ w₁ i *
            ((B t j : FractionRing F[X]) * tF F ^ w₂ j) *
            ((C t o : FractionRing F[X]) / D * (tF F ^ w₃ o)⁻¹) =
            ((M i j o : ℤ) : FractionRing F[X]) / D * (tF F ^ (w₁ i + w₂ j) * (tF F ^ w₃ o)⁻¹) := by
          simp only [M, Int.cast_sum, Int.cast_mul, Finset.sum_div, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [pow_add]
          ring
        rw [hsum]
        simp only [Q]
        split_ifs with h
        · rw [map_mul, map_pow, algebraMap_C_eq, map_div₀, map_intCast, map_intCast,
            ← pow_sub₀ _ hτ h]
          rfl
        · rw [show M i j o = 0 from hlow i j o (by omega), map_zero]
          simp }


/-- The exponent `k` and the position `(i, j)` of the basis element `t^k E_ij` with a given index. -/
def dec (I : Fin (2 * (2 * 2))) : Fin 2 × Fin 2 × Fin 2 :=
  ((finProdFinEquiv.symm I).1, finProdFinEquiv.symm (finProdFinEquiv.symm I).2)

/-- The structure constants `(t^k E_ij)(t^l E_rs) = δ_jr t^(k+l) E_is`, with `t² = 0`, over the integers. -/
def tableZ : Tensor (2 * (2 * 2)) (2 * (2 * 2)) (2 * (2 * 2)) ℤ := fun I J O =>
  if (dec I).2.2 = (dec J).2.1 ∧ (dec O).2.1 = (dec I).2.1 ∧ (dec O).2.2 = (dec J).2.2 ∧
      ((dec I).1 : ℕ) + (dec J).1 = (dec O).1 then 1 else 0

theorem mod_coeff (R : Type) [Field R] (k l m : Fin 2) :
    ((X ^ (k : ℕ) * X ^ (l : ℕ) : R[X]) %ₘ X ^ 2).coeff m = if (k : ℕ) + l = m then 1 else 0 := by
  have h0 : (1 : R[X]) %ₘ X ^ 2 = 1 :=
    (modByMonic_eq_self_iff (monic_X_pow 2)).mpr (by rw [degree_one, degree_X_pow]; norm_num)
  have h1 : (X : R[X]) %ₘ X ^ 2 = X :=
    (modByMonic_eq_self_iff (monic_X_pow 2)).mpr (by rw [degree_X, degree_X_pow]; norm_num)
  fin_cases k <;> fin_cases l <;> fin_cases m <;>
    simp [h0, h1, ← pow_two, coeff_one, coeff_X]

theorem structure_eq (R : Type) [Field R] (I J O : Fin (2 * (2 * 2))) :
    structureTensor (MatrixAlgebrasOverTruncatedPolynomialRings.basis 2 2 R) I J O = (tableZ I J O : R) := by
  obtain ⟨⟨k, ij⟩, rfl⟩ := finProdFinEquiv.surjective I
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective ij
  obtain ⟨⟨l, ij'⟩, rfl⟩ := finProdFinEquiv.surjective J
  obtain ⟨⟨i', j'⟩, rfl⟩ := finProdFinEquiv.surjective ij'
  obtain ⟨⟨m, pq⟩, rfl⟩ := finProdFinEquiv.surjective O
  obtain ⟨⟨p, q⟩, rfl⟩ := finProdFinEquiv.surjective pq
  rw [structureTensor_apply, MatrixAlgebrasOverTruncatedPolynomialRings.basis, matrixBasisOver_apply,
    matrixBasisOver_apply, matrixBasisOver_repr]
  simp only [tableZ, dec, Equiv.symm_apply_apply]
  by_cases hj : j = i'
  · subst hj
    rw [Matrix.single_mul_single_same, Matrix.single_apply]
    by_cases hpq : i = p ∧ j' = q
    · obtain ⟨rfl, rfl⟩ := hpq
      simp only [and_self, ite_true, true_and]
      rw [TruncatedCoefficients.basis, monicQuotientBasis_apply, monicQuotientBasis_apply,
        ← AdjoinRoot.mk_X, ← map_pow, ← map_pow, ← map_mul, monicQuotientBasis_repr_mk, mod_coeff]
      split_ifs <;> simp
    · rw [ite_eq_right (fun h => hpq ⟨h.1, h.2⟩), ite_eq_right (fun h => hpq ⟨h.2.1.symm, h.2.2.1.symm⟩)]
      simp
  · rw [Matrix.single_mul_single_of_ne _ _ _ _ hj, ite_eq_right (fun h => hj h.1)]
    simp

/-- First factors: Strassen's left factors times the evaluations of `x_0 + v x_1` at `v = 0, 1`. -/
def Atab : List (List ℤ) := [[1, 0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 1, 1, 0, 0, 1], [0, 0, 1, 1, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0, 1, 1], [1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 1], [1, 1, 0, 0, 0, 0, 0, 0], [1, 1, 0, 0, 1, 1, 0, 0], [-1, 0, 1, 0, 0, 0, 0, 0], [-1, 0, 1, 0, -1, 0, 1, 0], [0, 1, 0, -1, 0, 0, 0, 0], [0, 1, 0, -1, 0, 1, 0, -1]]

/-- Second factors. -/
def Btab : List (List ℤ) := [[1, 0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 1, 1, 0, 0, 1], [1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 1, 0, 0, 0], [0, 1, 0, -1, 0, 0, 0, 0], [0, 1, 0, -1, 0, 1, 0, -1], [-1, 0, 1, 0, 0, 0, 0, 0], [-1, 0, 1, 0, -1, 0, 1, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 1], [1, 1, 0, 0, 0, 0, 0, 0], [1, 1, 0, 0, 1, 1, 0, 0], [0, 0, 1, 1, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0, 1, 1]]

/-- Output vectors: Strassen's outputs times the interpolation vectors `(1, -1)` and `(0, 1)`. -/
def Ctab : List (List ℤ) := [[1, 0, 0, 1, -1, 0, 0, -1], [0, 0, 0, 0, 1, 0, 0, 1], [0, 0, 1, -1, 0, 0, -1, 1], [0, 0, 0, 0, 0, 0, 1, -1], [0, 1, 0, 1, 0, -1, 0, -1], [0, 0, 0, 0, 0, 1, 0, 1], [1, 0, 1, 0, -1, 0, -1, 0], [0, 0, 0, 0, 1, 0, 1, 0], [-1, 1, 0, 0, 1, -1, 0, 0], [0, 0, 0, 0, -1, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 1], [1, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0]]

/-- The table `L` as a function of a term and a basis index. -/
def tab (L : List (List ℤ)) (t : Fin 14) (i : Fin (2 * (2 * 2))) : ℤ := (L.getD t.val []).getD i.val 0

/-- The weight `k` of the basis element `t^k E_ij`. -/
def wt (I : Fin (2 * (2 * 2))) : ℕ := (I : ℕ) / 4

theorem main  :
    OpenTanuki.bilinearBorderRank (Catalogue.matrixMultiplicationOverTruncatedPolynomials 2 2 ℂ) ≤ 14 := by
  rw [Catalogue.matrixMultiplicationOverTruncatedPolynomials,
    bilinearBorderRank_mul_eq (MatrixAlgebrasOverTruncatedPolynomialRings.basis 2 2 ℂ)]
  have hT : structureTensor (MatrixAlgebrasOverTruncatedPolynomialRings.basis 2 2 ℂ) =
      fun I J O => (tableZ I J O : ℂ) := by
    funext I J O
    exact structure_eq ℂ I J O
  rw [hT]
  exact borderRank_le_of_weighted ℂ tableZ (tab Atab) (tab Btab) (tab Ctab) 1 wt wt wt
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

end MatrixAlgebrasOverTruncatedPolynomialRings.R003463