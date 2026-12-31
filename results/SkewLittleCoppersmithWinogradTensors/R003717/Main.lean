import Catalogue.Maps.SkewLittleCoppersmithWinogradTensors
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Catalogue.KoszulCertificate
import OpenTanuki.Border.Degeneration
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Complex.Basic

/-! The skew little Coppersmith-Winograd tensor with `q = 2` has border rank five over `ℂ`. With
the weights `0` on the index `0` of the first two factors and `1` on the others, and `2`, `1`, `1`
on the third factor, the tensor is the face of minimal weight of an integer tensor of rank five,
which gives a degeneration. The degree-one Koszul flattening has full rank nine, so the border
rank is at least five. -/

namespace SkewLittleCoppersmithWinogradTensors.R003717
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


/-- The integer coefficient tensor, as a first Kronecker power. -/
def T : Tensor (3 ^ 1) (3 ^ 1) (3 ^ 1) ℤ := (skewLittleCoppersmithWinogradTensor 2 ℤ).kronPow 1

/-- The table `L` as a function of a term and an index. -/
def tab (L : List (List ℤ)) (t : Fin 5) (i : Fin (3 ^ 1)) : ℤ := (L.getD t.val []).getD i.val 0

/-- The index `k` of the first Kronecker power. -/
def e (k : Fin 3) : Fin (3 ^ 1) := Fin.cast (by norm_num) k

theorem tensor_cast : (skewLittleCoppersmithWinogradTensor 2 ℂ).kronPow 1 =
    fun i j o => ((T i j o : ℤ) : ℂ) := by
  have h : skewLittleCoppersmithWinogradTensor 2 ℂ =
      fun i j o => Int.castRingHom ℂ (skewLittleCoppersmithWinogradTensor 2 ℤ i j o) := by
    funext i j o
    simp only [skewLittleCoppersmithWinogradTensor, eq_intCast]
    split_ifs <;> simp
  rw [h, ← Tensor.kronPow_map]
  rfl

theorem upper : borderRank ((skewLittleCoppersmithWinogradTensor 2 ℂ).kronPow 1) ≤ 5 := by
  rw [tensor_cast]
  exact borderRank_le_of_weighted ℂ T (tab [[1, 1, 1], [1, 0, -1], [1, -1, 1], [1, -1, 1], [-1, 1, 1]]) (tab [[1, -1, 1], [1, -1, -1], [-1, 1, -1], [1, 0, 1], [-1, 0, 1]])
    (tab [[1, 2, 1], [-2, 0, -2], [-1, 6, -1], [-2, 4, 0], [2, 0, 0]]) 4
    (fun i => ([0, 1, 1] : List ℕ).getD i.val 0) (fun i => ([0, 1, 1] : List ℕ).getD i.val 0)
    (fun i => ([2, 1, 1] : List ℕ).getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

theorem lower : 5 ≤ borderRank ((skewLittleCoppersmithWinogradTensor 2 ℂ).kronPow 1) := by
  rw [tensor_cast]
  have h := le_borderRank_of_int_koszul ℂ T (fun (i : Fin 3) x => if i.val = x.val then 1 else 0)
    ![(0, e 0), (0, e 1), (0, e 2), (1, e 0), (1, e 1), (1, e 2), (2, e 0), (2, e 1), (2, e 2)]
    ![((0, 1), e 0), ((0, 1), e 1), ((0, 1), e 2), ((0, 2), e 0), ((0, 2), e 1), ((0, 2), e 2),
      ((1, 2), e 0), ((1, 2), e 1), ((1, 2), e 2)]
    ![![0, 0, 2, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, -1, 0, 0, 0, 1], ![0, 0, 0, 0, 0, -2, 0, 0, 0], ![0, -2, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, -2, 0], ![1, 0, 0, 0, 1, 0, 0, 0, -1], ![-1, 0, 0, 0, -1, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0, -2, 0, 0], ![0, 0, 0, 2, 0, 0, 0, 0, 0]] 2 (by decide +kernel) (by norm_num)
  norm_num at h
  omega

theorem main (_hq : Even 2) :
    OpenTanuki.bilinearBorderRank (Catalogue.skewLittleCoppersmithWinogradTensors 2 1 _hq ℂ) = 5 := by
  rw [bilinearBorderRank_of_eval _ _ fun _ _ => rfl]
  exact le_antisymm upper lower

end SkewLittleCoppersmithWinogradTensors.R003717