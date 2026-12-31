import Catalogue.TruncatedPolynomialAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Catalogue.SelectionFlattening
import OpenTanuki.Border.Degeneration
import OpenTanuki.Border.BaseChange
import Mathlib.LinearAlgebra.Vandermonde

/-! Over every field `F`, multiplication in `F[x]/(x^n)` has border rank `n`. Over the field
`K := F(t)` the `n` powers `v_l := t^l`, `l < n`, are distinct, so the Vandermonde matrix of these
nodes has an inverse `c`. The products of `∑_i v_l^i (x^i)*` and `∑_j v_l^j (x^j)*` with the vectors
`∑_k c_{k l} x^k` sum to the tensor of `x^i x^j ↦ x^{i+j} mod ∏_l (x - v_l)`, which agrees with the
structure tensor where `i + j < n` and vanishes where `i + j < k`. With the weights `i`, `j`, `k`
this is a degeneration of length `n` over `K`, and border rank does not change under the extension
from `F` to `K`. The unit `1` gives an identity slice of the structure tensor, so the border rank is
at least `n`. -/

namespace TruncatedPolynomialAlgebras.R003507
open OpenTanuki Catalogue Polynomial Module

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
equals `T` where `w₁ i + w₂ j = w₃ o`. If `T` vanishes off that face, then `T` has border rank at
most `r`. -/
theorem borderRank_le_of_weightedF {m n k r : ℕ} (F : Type*) [Field F] (T : Tensor m n k F)
    (A : Fin r → Fin m → F) (B : Fin r → Fin n → F) (C : Fin r → Fin k → F)
    (w₁ : Fin m → ℕ) (w₂ : Fin n → ℕ) (w₃ : Fin k → ℕ)
    (hlow : ∀ i j o, w₁ i + w₂ j < w₃ o → ∑ t, A t i * B t j * C t o = 0)
    (heq : ∀ i j o, w₁ i + w₂ j = w₃ o → ∑ t, A t i * B t j * C t o = T i j o)
    (hT : ∀ i j o, w₁ i + w₂ j ≠ w₃ o → T i j o = 0) :
    borderRank T ≤ r := by
  classical
  have hτ := tF_ne_zero F
  let M : Tensor m n k F := fun i j o => ∑ t, A t i * B t j * C t o
  let Q : Tensor m n k F[X] := fun i j o =>
    if w₃ o ≤ w₁ i + w₂ j then Polynomial.C (M i j o) * X ^ (w₁ i + w₂ j - w₃ o) else 0
  refine HasPolynomialDegeneration.borderRank_le ⟨Q, fun i j o => ?_, ⟨?_⟩⟩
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

/-- Distinct nodes have an invertible Vandermonde matrix. -/
theorem vand_inv (F : Type*) [Field F] {N : ℕ} (v : Fin N → F) (hv : Function.Injective v) :
    ∃ Cv : Matrix (Fin N) (Fin N) F,
      ∀ e' e : Fin N, ∑ l, Cv e' l * v l ^ (e : ℕ) = if e' = e then 1 else 0 := by
  have hdet : IsUnit (Matrix.vandermonde v).det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hv)
  refine ⟨(Matrix.vandermonde v)⁻¹, fun e' e => ?_⟩
  have h := congrFun (congrFun (Matrix.nonsing_inv_mul _ hdet) e') e
  rw [Matrix.mul_apply] at h
  simpa [Matrix.vandermonde_apply, Matrix.one_apply] using h

/-- The powers `t^l`, `l < n`, are distinct in `F(t)`. -/
theorem tF_pow_injective (F : Type*) [Field F] (n : ℕ) :
    Function.Injective (fun l : Fin n => tF F ^ (l : ℕ)) := by
  intro a b h
  simp only [tF, ← map_pow] at h
  have h' := congrArg natDegree (IsFractionRing.injective F[X] (FractionRing F[X]) h)
  simp only [natDegree_X_pow] at h'
  exact Fin.ext h'

/-- The structure tensor of `F[x]/(x^n)` in the basis `1, x, …, x^(n-1)`. -/
def truncT (n : ℕ) (F : Type*) [Field F] : Tensor n n n F :=
  fun i j k => if (i : ℕ) + j = k then 1 else 0

/-- In the basis `1, x, …, x^(n-1)` of `R[x]/(x^n)`, the product of `x^i` and `x^j` is `x^(i+j)`
when `i + j < n` and `0` otherwise. -/
theorem structureTensor_truncated (R : Type) [CommRing R] (n : ℕ) (i j k : Fin n) :
    structureTensor (TruncatedPolynomialAlgebras.basis n R) i j k =
      ((if (i : ℕ) + j = k then 1 else 0 : ℤ) : R) := by
  rw [structureTensor_apply]
  simp only [TruncatedPolynomialAlgebras.basis, monicQuotientBasis_apply, ← pow_add]
  by_cases h : (i : ℕ) + j < n
  · rw [show AdjoinRoot.root (Polynomial.X ^ n : Polynomial R) ^ ((i : ℕ) + j) =
        monicQuotientBasis (Polynomial.X ^ n) n (Polynomial.degree_X_pow_le n)
          (Polynomial.coeff_X_pow_self n) ⟨(i : ℕ) + j, h⟩ by
        rw [monicQuotientBasis_apply], Basis.repr_self, Finsupp.single_apply]
    by_cases hk : (i : ℕ) + j = k
    · simp [hk]
    · simp [hk, Fin.ext_iff]
  · have hz : AdjoinRoot.root (Polynomial.X ^ n : Polynomial R) ^ ((i : ℕ) + j) = 0 := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
      rw [hm, pow_add, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self, zero_mul]
    have hk : (i : ℕ) + j ≠ k := fun e => h (e ▸ k.isLt)
    simp [hz, hk]

theorem truncT_upper (n : ℕ) (F : Type*) [Field F] : borderRank (truncT n F) ≤ n := by
  let K := FractionRing F[X]
  have e : (fun i j o => algebraMap F K (truncT n F i j o)) = truncT n K := by
    funext i j o
    simp only [truncT]
    split_ifs <;> simp
  rw [← borderRank_map (L := K), e]
  obtain ⟨Cv, hCv⟩ := vand_inv K _ (tF_pow_injective F n)
  have key : ∀ (i j o : Fin n) (h : (i : ℕ) + j < n),
      ∑ l : Fin n, (tF F ^ (l : ℕ)) ^ (i : ℕ) * (tF F ^ (l : ℕ)) ^ (j : ℕ) * Cv o l =
        if o = ⟨(i : ℕ) + j, h⟩ then 1 else 0 := by
    intro i j o h
    rw [← hCv o ⟨(i : ℕ) + j, h⟩]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← pow_add, mul_comm]
  refine borderRank_le_of_weightedF K (truncT n K) (fun l i => (tF F ^ (l : ℕ)) ^ (i : ℕ))
    (fun l j => (tF F ^ (l : ℕ)) ^ (j : ℕ)) (fun l o => Cv o l) (fun i => (i : ℕ))
    (fun j => (j : ℕ)) (fun o => (o : ℕ)) ?_ ?_ ?_
  · intro i j o h
    have ho : ¬ o = ⟨(i : ℕ) + j, by omega⟩ := fun h' => by
      rw [Fin.ext_iff] at h'
      simp only at h'
      omega
    rw [key i j o (by omega)]
    simp only [ho, ↓reduceIte]
  · intro i j o h
    have ho : o = ⟨(i : ℕ) + j, by omega⟩ := Fin.ext h.symm
    rw [key i j o (by omega)]
    simp [ho, truncT]
  · intro i j o h
    simp [truncT, h]

theorem truncT_lower (n : ℕ) (F : Type*) [Field F] : n ≤ borderRank (truncT n F) := by
  refine le_borderRank_of_selection_third _ (fun o => (⟨0, Nat.zero_lt_of_lt o.isLt⟩, o))
    fun o o' => ?_
  simp only [truncT, zero_add]
  by_cases h : o = o'
  · subst h
    simp
  · have h1 : ¬ ((o' : ℕ) = o) := fun h' => h (Fin.ext h'.symm)
    simp only [h1, h, ↓reduceIte]

/-- Over every field, multiplication in `R[x]/(x^n)` has border rank `n`. -/
theorem truncated_borderRank (n : ℕ) (R : Type) [Field R] :
    OpenTanuki.bilinearBorderRank (Catalogue.truncatedPolynomialMultiplication n R) = n := by
  rw [Catalogue.truncatedPolynomialMultiplication,
    bilinearBorderRank_mul_eq (TruncatedPolynomialAlgebras.basis n R)]
  have e : structureTensor (TruncatedPolynomialAlgebras.basis n R) = truncT n R := by
    funext i j k
    rw [structureTensor_truncated]
    simp only [truncT]
    split_ifs <;> simp
  rw [e]
  exact le_antisymm (truncT_upper n R) (truncT_lower n R)

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 2) :
    OpenTanuki.bilinearBorderRank (Catalogue.truncatedPolynomialMultiplication 11 R) = 11 := by
  have _ := hcard
  exact truncated_borderRank 11 R

end TruncatedPolynomialAlgebras.R003507