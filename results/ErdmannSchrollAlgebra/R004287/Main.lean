import Catalogue.ErdmannSchrollAlgebra
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Border.Degeneration
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Complex.Basic

/-! Multiplication in the Erdmann-Schroll algebra over `ℂ` has border rank at most `17`. In `ℂ^3 × M_2(ℂ) × M_2(ℂ)` with matrix units `E_ij` and `E'_ij` and idempotents `f_1, f_2, f_3`, take `e_1 := f_1 + f_2 + E_11 + E'_11`, `e_2 := f_3 + E_22 + E'_22`, `α := E_12 + E'_12`, `β := E_21 + 2 E'_21`, `ε := f_1 - 2 f_2`, and the products of `α` and `β` for the longer paths. With the weights `0` on `e_1, e_2`, `1` on `α, β`, `2` on `ε, αβ, βα`, `3` on `αβα, βαβ`, and `4` on `(αβ)^2, (βα)^2`, the structure tensor of `ℂ^3 × M_2(ℂ)^2` in this basis vanishes below the face and equals that of the Erdmann-Schroll algebra on it, since `ε^2 ≡ (αβ)^2` and `εα ≡ βε ≡ 0` modulo terms of lower weight. Strassen's seven products for each factor `M_2(ℂ)` and one product for each factor `ℂ` give a degeneration of length `17`. -/

namespace ErdmannSchrollAlgebra.R004287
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


/-- The structure constants of the Erdmann-Schroll algebra as integers. -/
def Tz : Tensor 11 11 11 ℤ :=
  HopfQuiverLocal.relTensor (fun i j k => ErdmannSchrollAlgebra.product i j = some k) fun _ _ => 1

theorem tensor_cast : ErdmannSchrollAlgebra.tensor ℂ = fun a b c => ((Tz a b c : ℤ) : ℂ) := by
  funext a b c
  simp only [ErdmannSchrollAlgebra.tensor, Tz, HopfQuiverLocal.relTensor]
  split_ifs <;> simp

theorem upper : borderRank (ErdmannSchrollAlgebra.tensor ℂ) ≤ 17 := by
  rw [tensor_cast]
  exact borderRank_le_of_weighted ℂ _ ![![1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1], ![0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1], ![1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0], ![0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1], ![1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0], ![-1, 0, 0, 1, 0, -1, 0, 0, 1, -1, 0], ![0, -1, 1, 0, 0, 0, -1, 1, 0, 0, -1], ![1, 1, 0, 0, 0, 2, 2, 0, 0, 4, 4], ![0, 1, 0, 2, 0, 0, 2, 0, 4, 0, 4], ![1, 0, 0, 0, 0, 2, 0, 0, 0, 4, 0], ![0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 4], ![1, 0, 1, 0, 0, 2, 0, 2, 0, 4, 0], ![-1, 0, 0, 2, 0, -2, 0, 0, 4, -4, 0], ![0, -1, 1, 0, 0, 0, -2, 2, 0, 0, -4], ![1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]] ![![1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1], ![1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0], ![0, -1, 1, 0, 0, 0, -1, 1, 0, 0, -1], ![-1, 0, 0, 1, 0, -1, 0, 0, 1, -1, 0], ![0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1], ![1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0], ![0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1], ![1, 1, 0, 0, 0, 2, 2, 0, 0, 4, 4], ![1, 0, 0, 0, 0, 2, 0, 0, 0, 4, 0], ![0, -1, 1, 0, 0, 0, -2, 2, 0, 0, -4], ![-1, 0, 0, 2, 0, -2, 0, 0, 4, -4, 0], ![0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 4], ![1, 0, 1, 0, 0, 2, 0, 2, 0, 4, 0], ![0, 1, 0, 2, 0, 0, 2, 0, 4, 0, 4], ![1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
    ![![0, 0, 0, 0, 0, 12, 12, 0, 0, -6, -6], ![0, 0, 0, 12, 0, 0, -12, 0, -6, 0, 6], ![0, 0, 12, 0, 0, 0, 12, -6, 0, 0, -6], ![0, 0, 0, 12, 0, 12, 0, 0, -6, -6, 0], ![0, 0, 12, 0, 0, -12, 0, -6, 0, 6, 0], ![0, 0, 0, 0, 0, 0, 12, 0, 0, 0, -6], ![0, 0, 0, 0, 0, 12, 0, 0, 0, -6, 0], ![0, 0, 0, 0, 0, -3, -3, 0, 0, 3, 3], ![0, 0, 0, -3, 0, 0, 3, 0, 3, 0, -3], ![0, 0, -6, 0, 0, 0, -3, 6, 0, 0, 3], ![0, 0, 0, -3, 0, -3, 0, 0, 3, 3, 0], ![0, 0, -6, 0, 0, 3, 0, 6, 0, -3, 0], ![0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 3], ![0, 0, 0, 0, 0, -3, 0, 0, 0, 3, 0], ![4, 0, 0, 0, 2, -6, 0, 0, 0, 2, 0], ![2, 0, 0, 0, -2, -3, 0, 0, 0, 1, 0], ![0, 6, 0, 0, 0, 0, -9, 0, 0, 0, 3]] 6
    ![0, 0, 1, 1, 2, 2, 2, 3, 3, 4, 4] ![0, 0, 1, 1, 2, 2, 2, 3, 3, 4, 4] ![0, 0, 1, 1, 2, 2, 2, 3, 3, 4, 4]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

theorem main  :
    OpenTanuki.bilinearBorderRank (Catalogue.erdmannSchrollMultiplication ℂ) ≤ 17 := by
  refine (OpenTanuki.Phase1.bilinearBorderRank_structAlg _).trans_le ?_
  exact upper

end ErdmannSchrollAlgebra.R004287