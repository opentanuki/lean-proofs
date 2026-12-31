import Catalogue.Sl3LieAlgebra
import Catalogue.RankHelpers.NonassociativeBounds

/-! Over every field in which `210` is invertible, the bracket of `𝔰𝔩_3` has tensor rank at most `19`. A bilinear
algorithm with 19 products of linear forms, with rational coefficients whose denominators divide a power of `210`,
computes the bracket in the basis `E_12, E_13, E_21, E_23, E_31, E_32, H_1, H_2`; after clearing denominators it is an
integer decomposition of `564480` times the structure tensor, checked entry by entry. -/

namespace SpecialLinearLieAlgebras.R020930
open OpenTanuki OpenTanuki.Phase1 Catalogue

/-- The left factors, scaled to integers. -/
def leftZ : Fin 19 → Fin (3 * 3 - 1) → ℤ := ![![0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0],
    ![-48, 0, 147, 0, -84, -112, 168, -84],
    ![0, 1, 0, 0, 0, 0, 0, 0],
    ![-112, 60, -42, -105, -24, 48, -108, 144],
    ![48, -84, 0, -63, 0, 112, -84, 168],
    ![0, 0, 0, 0, 0, 1, 0, 0],
    ![-16, 20, -6, -15, -8, 16, -4, 32],
    ![48, -140, -42, -105, -56, 112, -28, 224],
    ![-16, 0, 21, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0],
    ![16, -20, -14, -35, -8, 16, -36, 48],
    ![-112, 140, -42, -105, 56, 48, -28, 224],
    ![0, 1, 0, 0, 1, 0, 0, 0],
    ![112, 0, -63, 0, 84, -48, 168, -84],
    ![-112, 84, 0, -147, 0, 48, -84, 168],
    ![48, -60, -42, -105, 24, 112, -108, 144],
    ![0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 21, 0, 16, 0, 0]]

/-- The right factors, scaled to integers. -/
def rightZ : Fin 19 → Fin (3 * 3 - 1) → ℤ := ![![0, 4, 3, 3, 4, 0, -4, -4],
    ![-16, 0, 49, 0, 28, -16, 56, -28],
    ![0, 0, 105, 0, 84, 32, 0, 0],
    ![0, 4, -3, -3, 4, 0, 4, 4],
    ![8, -6, -3, -3, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0],
    ![48, -84, 0, -63, 0, 112, -84, 168],
    ![-20, 35, 0, 0, 14, -8, 0, 0],
    ![0, 0, 0, 0, 7, -4, 0, 0],
    ![112, 0, 147, 0, 84, -48, 168, -84],
    ![112, 0, -63, 0, 84, -48, 168, -84],
    ![0, 0, 1, 1, 0, 0, 0, 0],
    ![-4, 7, 0, 0, 0, 0, 0, 0],
    ![0, -4, 3, 3, 4, 0, -4, -4],
    ![1, 0, 0, 0, 0, 0, 0, 0],
    ![40, -42, 0, -21, 0, 0, 0, 0],
    ![0, 0, 15, 15, 12, 16, 0, 0],
    ![16, -28, 0, -49, 0, 16, -28, 56],
    ![48, -84, 0, -147, 0, 112, -84, 168]]

/-- The output factors, scaled to integers. -/
def outZ : Fin 19 → Fin (3 * 3 - 1) → ℤ := ![![-123480, -70560, 0, 0, -70560, 123480, -70560, -70560],
    ![-7938, -10584, 14112, -14112, 0, 0, 10584, 0],
    ![0, 0, -64, 0, 0, 0, 0, 0],
    ![123480, -70560, 0, 0, -70560, -123480, 70560, 70560],
    ![0, 1176, 0, 1568, 0, 0, 0, 0],
    ![0, 0, 12800, 0, -13440, -6720, 0, 0],
    ![0, 0, 8960, -3840, -6720, 11760, 0, -6720],
    ![-1764, 0, 0, 0, 0, 1764, 0, 0],
    ![504, 0, 576, 0, -1008, -504, 0, 0],
    ![126, 168, 96, 224, 0, 0, -168, 0],
    ![-4704, 2688, 1536, 3584, 0, 0, -2688, 0],
    ![0, 10584, 35280, 14112, -26460, 0, 0, 0],
    ![1260, 1008, 0, -576, 0, -1260, 0, 0],
    ![123480, 70560, 0, 0, -70560, -123480, 70560, 70560],
    ![6720, 5376, 0, 2048, 0, 0, 0, 0],
    ![0, 0, 0, -320, 0, 0, 0, 0],
    ![0, 0, -784, 0, 588, 0, 0, 0],
    ![0, 0, 35280, -35280, -26460, 19845, 0, -26460],
    ![0, 0, -560, 240, 420, -315, 0, 420]]

set_option maxHeartbeats 4000000 in
theorem decomp : ∀ a b c, 564480 * Tensor.slBracket ℤ 3 a b c = ∑ t, leftZ t a * rightZ t b * outZ t c := by
  decide +kernel

theorem main (F : Type) [Field F] [Invertible (210 : F)] :
    OpenTanuki.bilinearRank (Catalogue.sl3LieBracket F) ≤ 19 := by
  have e : OpenTanuki.bilinearRank (Catalogue.sl3LieBracket F) = tensorRank (Tensor.slBracket F 3) :=
    algebraRank_structAlg _
  rw [e]
  have hT : Tensor.slBracket F 3 = fun a b c => ((Tensor.slBracket ℤ 3 a b c : ℤ) : F) := by
    funext a b c
    exact Tensor.slBracket_eq_cast F 3 a b c
  rw [hT]
  have hD : (((564480 : ℤ) : F)) * ((6700478203125 : ℤ) * ⅟(210 : F) ^ 8) = 1 := by
    have h := mul_invOf_self (210 : F)
    calc (((564480 : ℤ) : F)) * ((6700478203125 : ℤ) * ⅟(210 : F) ^ 8) = (210 : F) ^ 8 * ⅟(210 : F) ^ 8 := by
          push_cast; ring
      _ = 1 := by rw [← mul_pow, h, one_pow]
  exact tensorRank_le
    { a := fun t i => (leftZ t i : F)
      b := fun t j => (rightZ t j : F)
      c := fun t o => (outZ t o : F) * ((6700478203125 : ℤ) * ⅟(210 : F) ^ 8)
      coefficients := fun i j o => by
        have h := congrArg (fun z : ℤ => (z : F)) (decomp i j o)
        push_cast at h
        calc ((Tensor.slBracket ℤ 3 i j o : ℤ) : F)
            = ((564480 : ℤ) : F) * ((6700478203125 : ℤ) * ⅟(210 : F) ^ 8) * ((Tensor.slBracket ℤ 3 i j o : ℤ) : F) := by
              rw [hD, one_mul]
          _ = (∑ t, (leftZ t i : F) * (rightZ t j : F) * (outZ t o : F)) * ((6700478203125 : ℤ) * ⅟(210 : F) ^ 8) := by
              push_cast at h ⊢
              rw [← h]
              ring
          _ = ∑ t, (leftZ t i : F) * (rightZ t j : F) * ((outZ t o : F) * ((6700478203125 : ℤ) * ⅟(210 : F) ^ 8)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun t _ => ?_
              ring }

end SpecialLinearLieAlgebras.R020930