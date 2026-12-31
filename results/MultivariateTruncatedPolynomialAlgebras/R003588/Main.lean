import Catalogue.MultivariateTruncatedPolynomialAlgebras
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.SelectionFlattening
import OpenTanuki.Border.Degeneration
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Basic.Complex.Basic

/-! Multiplication in `ℂ[x, y]/(x^a, y^b)` has border rank `ab`. Its structure tensor is a
relabelling of the Kronecker product of the structure tensors of `ℂ[x]/(x^a)` and `ℂ[y]/(y^b)`.
With the weight `deg` and the nodes `x_l := l`, `l < a`, the products of `∑_i x_l^i (x^i)*` and
`∑_j x_l^j (x^j)*` with the vectors `∑_k c_{k l} x^k`, where `c` inverts the Vandermonde matrix of
the nodes, sum to a tensor that agrees with the structure tensor of `ℂ[x]/(x^a)` on and below the
face `i + j = k`; this is a degeneration of length `a`, and degenerations multiply under Kronecker
products. The slice at the monomial `1` is the identity, so the third flattening has full rank. -/

namespace MultivariateTruncatedPolynomialAlgebras.R003588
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


theorem vand_inv (F : Type*) [Field F] {N : ℕ} (v : Fin N → F) (hv : Function.Injective v) :
    ∃ Cv : Matrix (Fin N) (Fin N) F,
      ∀ e' e : Fin N, ∑ l, Cv e' l * v l ^ (e : ℕ) = if e' = e then 1 else 0 := by
  have hdet : IsUnit (Matrix.vandermonde v).det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hv)
  refine ⟨(Matrix.vandermonde v)⁻¹, fun e' e => ?_⟩
  have h := congrFun (congrFun (Matrix.nonsing_inv_mul _ hdet) e') e
  rw [Matrix.mul_apply] at h
  simpa [Matrix.vandermonde_apply, Matrix.one_apply] using h

/-- The structure tensor of `ℂ[x]/(x^a)` in the monomial basis. -/
def P (a : ℕ) : Tensor a a a ℂ := fun i j k => if (i : ℕ) + j = k then 1 else 0

theorem p_hpd (a : ℕ) : HasPolynomialDegeneration (P a) a := by
  have hv : Function.Injective (fun l : Fin a => ((l : ℕ) : ℂ)) := by
    intro i j h
    simp only [Nat.cast_inj] at h
    exact Fin.ext h
  obtain ⟨Cv, hCv⟩ := vand_inv ℂ _ hv
  have key : ∀ (i j : ℕ) (k : Fin a) (hij : i + j < a),
      ∑ l : Fin a, ((l : ℕ) : ℂ) ^ i * ((l : ℕ) : ℂ) ^ j * Cv k l =
        if k = ⟨i + j, hij⟩ then 1 else 0 := by
    intro i j k hij
    rw [← hCv k ⟨i + j, hij⟩]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [pow_add]
    ring
  refine hpd_of_weightedF ℂ (P a)
    (fun l i => ((l : ℕ) : ℂ) ^ (i : ℕ)) (fun l j => ((l : ℕ) : ℂ) ^ (j : ℕ)) (fun l k => Cv k l)
    (fun i => (i : ℕ)) (fun j => (j : ℕ)) (fun k => (k : ℕ)) ?_ ?_ ?_
  · intro i j k h
    rw [key i j k (by omega), ite_eq_right_of_eq_false _ _ (eq_false (by
      intro h'; simp only [Fin.ext_iff] at h'; omega))]
  · intro i j k h
    rw [key i j k (by omega), ite_eq_left_of_eq_true _ _ (eq_true (by simp only [Fin.ext_iff]; omega))]
    simp only [P]
    rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  · intro i j k h
    simp only [P]
    rw [ite_eq_right_of_eq_false _ _ (eq_false h)]

theorem hN (a b : ℕ) : ∏ i, ![a, b] i = a * b := by simp [Fin.prod_univ_two]

theorem digit0 (a b x : ℕ) (hx : x < a * b) : mixedDigit ![a, b] x 0 = x / b := by
  have e : Finset.univ.filter (fun s : Fin 2 => (0 : Fin 2) < s) = {1} := by decide
  simp only [mixedDigit, e, Finset.prod_singleton, Matrix.cons_val_one, Matrix.cons_val_zero]
  exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hx))

theorem digit1 (a b x : ℕ) : mixedDigit ![a, b] x 1 = x % b := by
  have e : Finset.univ.filter (fun s : Fin 2 => (1 : Fin 2) < s) = ∅ := by decide
  simp [mixedDigit, e]

theorem tensor_eq (a b : ℕ) : MultivariateTruncatedPolynomialAlgebras.tensor 2 ![a, b] ℂ =
    ((P a).kron (P b)).reindex (Fin.cast (hN a b)) (Fin.cast (hN a b)) (Fin.cast (hN a b)) := by
  funext x y z
  have hx : (x : ℕ) < a * b := hN a b ▸ x.isLt
  have hy : (y : ℕ) < a * b := hN a b ▸ y.isLt
  have hz : (z : ℕ) < a * b := hN a b ▸ z.isLt
  simp only [MultivariateTruncatedPolynomialAlgebras.tensor, Tensor.reindex, Tensor.kron, P,
    finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat, Fin.val_cast, Fin.forall_fin_two,
    digit0 a b _ hx, digit0 a b _ hy, digit0 a b _ hz, digit1]
  split_ifs <;> simp_all

theorem main (a b : ℕ) (h_a : 2 ≤ a) (h_b : 2 ≤ b) :
    OpenTanuki.bilinearBorderRank (Catalogue.bivariateTruncatedPolynomialMultiplication a b ℂ) = (a * b) := by
  refine (OpenTanuki.Phase1.bilinearBorderRank_structAlg _).trans ?_
  rw [tensor_eq]
  apply le_antisymm
  · obtain ⟨Q, hQ, ⟨d⟩⟩ := (p_hpd a).kron (p_hpd b)
    exact HasPolynomialDegeneration.borderRank_le ⟨Q.reindex _ _ _, fun i j o => hQ _ _ _, ⟨d.reindex _ _ _⟩⟩
  · refine (hN a b).symm.trans_le (le_borderRank_of_selection_third _
      (fun z => (Fin.cast (hN a b).symm (finProdFinEquiv (⟨0, by omega⟩, ⟨0, by omega⟩)), z))
      fun z z' => ?_)
    simp only [Tensor.reindex, Tensor.kron, P, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
    simp only [zero_add]
    have key : z = z' ↔ finProdFinEquiv.symm (Fin.cast (hN a b) z') =
        finProdFinEquiv.symm (Fin.cast (hN a b) z) := by
      constructor
      · rintro rfl
        rfl
      · intro h
        exact (Fin.cast_injective _ (finProdFinEquiv.symm.injective h)).symm
    simp only [key, Prod.ext_iff, Fin.ext_iff]
    split_ifs <;> simp_all

end MultivariateTruncatedPolynomialAlgebras.R003588