import Catalogue.SymmetricNakayamaAlgebras
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Border.Degeneration
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Complex.Basic

/-! Multiplication in the symmetric Nakayama algebra `N(2, 1)` over `ℂ` has border rank at most `9`. In `M_2(ℂ) × ℂ^2`, the elements `e_11 + f_0`, `e_12`, `e_11`, `e_22 + f_1`, `e_21`, `e_22` multiply as the paths `e_0`, `a_0`, `a_0 a_1`, `e_1`, `a_1`, `a_1 a_0` of `N(2, 1)` up to terms of higher path length. With the weight given by path length, the structure tensor of `M_2(ℂ) × ℂ^2` in that basis vanishes below the face and equals the structure tensor of `N(2, 1)` on it, and Strassen's seven products for `M_2(ℂ)` with one product for each factor `ℂ` give a degeneration of length `9`. -/

namespace SymmetricNakayamaAlgebras.R004583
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


/-- The structure constants of `N(2, 1)` as integers. -/
def Tz : Tensor (2 * (1 * 2 + 1)) (2 * (1 * 2 + 1)) (2 * (1 * 2 + 1)) ℤ :=
  HopfQuiverLocal.numbered finProdFinEquiv.symm
    (HopfQuiverLocal.relTensor (fun (p q w : Fin 2 × Fin (1 * 2 + 1)) => ((p.1 : ℕ) + p.2) % 2 = q.1 ∧
        w.1 = p.1 ∧ (p.2 : ℕ) + q.2 = w.2)
      fun _ _ => 1)

theorem tensor_cast : SymmetricNakayamaAlgebras.tensor 2 1 ℂ = fun a b c => ((Tz a b c : ℤ) : ℂ) := by
  funext a b c
  simp only [SymmetricNakayamaAlgebras.tensor, Tz, HopfQuiverLocal.numbered, HopfQuiverLocal.relTensor]
  split_ifs <;> simp

theorem upper : borderRank (SymmetricNakayamaAlgebras.tensor 2 1 ℂ) ≤ 9 := by
  rw [tensor_cast]
  exact borderRank_le_of_weighted ℂ _ ![![1, 0, 1, 1, 0, 1], ![0, 0, 0, 1, 1, 1], ![1, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 1], ![1, 1, 1, 0, 0, 0], ![-1, 0, -1, 0, 1, 0], ![0, 1, 0, -1, 0, -1], ![1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0]] ![![1, 0, 1, 1, 0, 1], ![1, 0, 1, 0, 0, 0], ![0, 1, 0, -1, 0, -1], ![-1, 0, -1, 0, 1, 0], ![0, 0, 0, 1, 0, 1], ![1, 1, 1, 0, 0, 0], ![0, 0, 0, 1, 1, 1], ![1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0]]
    ![![0, 0, 1, 0, 0, 1], ![0, 0, 0, 0, 1, -1], ![0, 1, 0, 0, 0, 1], ![0, 0, 1, 0, 1, 0], ![0, 1, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 0], ![1, 0, -1, 0, 0, 0], ![0, 0, 0, 1, 0, -1]] 1
    ![0, 1, 2, 0, 1, 2] ![0, 1, 2, 0, 1, 2] ![0, 1, 2, 0, 1, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

theorem main  :
    OpenTanuki.bilinearBorderRank (Catalogue.symmetricNakayamaMultiplication 2 1 ℂ) ≤ 9 := by
  refine (OpenTanuki.Phase1.bilinearBorderRank_structAlg _).trans_le ?_
  exact upper

end SymmetricNakayamaAlgebras.R004583