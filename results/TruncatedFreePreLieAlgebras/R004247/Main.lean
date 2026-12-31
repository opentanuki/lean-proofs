import Catalogue.TruncatedFreePreLieAlgebras
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.KoszulCertificate
import OpenTanuki.Border.Degeneration
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Complex.Basic

/-! Grafting in the truncated free pre-Lie algebra on rooted trees with at most `4` vertices has border rank at most `8`. With the weight given by the number of vertices, the structure tensor lives on the face of weight `0`, and `8` products with integer coefficients sum to `16896` times a tensor that agrees with it on and below that face. -/

namespace TruncatedFreePreLieAlgebras.R004247
open OpenTanuki Catalogue Polynomial

theorem h8 : (TruncatedFreePreLieAlgebras.basisTrees 4).length = 8 := by decide

/-- The integer structure constants, indexed by `Fin 8`. -/
def Tz : Tensor 8 8 8 ℤ := fun a b c =>
  TruncatedFreePreLieAlgebras.tensor 4 ℤ (Fin.cast h8.symm a) (Fin.cast h8.symm b) (Fin.cast h8.symm c)

theorem borderRank_cast3 {m m' : ℕ} (h : m = m') (T : Tensor m m m ℂ) :
    borderRank (fun a b c => T (Fin.cast h.symm a) (Fin.cast h.symm b) (Fin.cast h.symm c) :
      Tensor m' m' m' ℂ) = borderRank T := by
  subst h
  rfl

theorem tensor_cast : borderRank (TruncatedFreePreLieAlgebras.tensor 4 ℂ) =
    borderRank (fun a b c => ((Tz a b c : ℤ) : ℂ)) := by
  rw [← borderRank_cast3 h8]
  congr 1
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


theorem upper : borderRank (TruncatedFreePreLieAlgebras.tensor 4 ℂ) ≤ 8 := by
  rw [tensor_cast]
  exact borderRank_le_of_weighted ℂ _ ![![0, 2, 2, 0, 1, 2, 1, 2], ![-1, 2, -1, 1, 1, 2, 0, 0], ![1, 2, 2, 1, 1, 0, 0, 0], ![2, 1, -1, -1, 0, 2, -1, 1], ![-1, 1, 1, 2, 1, 1, 1, 2], ![1, 0, 1, -1, -1, 0, 1, 0], ![1, 1, 1, 1, 2, 1, 2, 1], ![2, 2, 1, 2, 0, 1, -1, 1]] ![![2, 0, 1, 2, 2, 2, -1, 0], ![2, 1, 1, -1, -1, 1, 1, -1], ![1, -1, 1, 0, -1, 1, 1, 1], ![-1, -1, 2, 2, -1, 1, 2, 1], ![2, 1, 2, 0, -1, 1, -1, -1], ![-1, 2, 2, -1, 0, 1, 1, 2], ![1, 0, -1, 1, 1, 1, 0, 1], ![1, 1, 2, 1, 2, 2, -1, 2]]
    ![![0, 0, 15488, 11264, 2211, -3399, 1485, 891], ![0, -8448, -5632, -5632, -2850, -582, 1410, 846], ![0, 0, -11264, -11264, -2238, 4262, -7074, -3118], ![0, 0, 0, 0, -468, -60, 4500, 2700], ![0, 0, 0, 0, 4560, 3184, -2256, -2480], ![0, 0, 0, 0, -7278, 150, -2802, 1698], ![0, 0, 0, 0, -15648, -5472, 4896, 9696], ![0, 0, 0, 0, 6546, 3222, 3342, -1374]] 16896
    ![1, 2, 3, 3, 4, 4, 4, 4] ![1, 2, 3, 3, 4, 4, 4, 4] ![1, 2, 3, 3, 4, 4, 4, 4]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

theorem main  :
    OpenTanuki.bilinearBorderRank (Catalogue.truncatedPreLieGrafting 4 ℂ) ≤ 8 := by
  refine (OpenTanuki.Phase1.bilinearBorderRank_structAlg _).trans_le ?_
  exact upper

end TruncatedFreePreLieAlgebras.R004247