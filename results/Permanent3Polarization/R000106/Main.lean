import Catalogue.Maps.Permanent3Polarization
import OpenTanuki.Catalogue.IntegerCertificate
import Mathlib.Analysis.Complex.Basic
import OpenTanuki.Bilinear.Quantities

/-! Border rank is at most tensor rank, so the following bound on the tensor rank bounds the border rank. Over the complex numbers, the polarization of the `3 × 3` permanent has tensor rank at most `16`. Its tensor is
the symmetric trilinear form `F` with `F(x, x, x) = 6 perm(x)`. By Glynn's formula `perm(X)` is a signed sum, with
the factor `1/4`, of the four products `∏_i (x_i1 + δ_2 x_i2 + δ_3 x_i3)`, and each product of three linear forms is
a signed sum of four cubes, `xyz = ((x+y+z)³ - (x+y-z)³ - (x-y+z)³ + (x-y-z)³)/24`. This writes `16` times the
tensor as a signed sum of sixteen cubes `ℓ ⊗ ℓ ⊗ ℓ` of linear forms with coefficients `0, ±1, ±2, ±3`. -/

namespace Permanent3Polarization.R000106
open OpenTanuki Catalogue

/-- The coefficient tensor of the polarization over the integers. -/
def tableZ : Tensor 9 9 9 ℤ := ![![![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]]]

theorem table_eq : ∀ i j o : Fin (3 * 3), permanent3Polarization ℤ (Pi.single i 1) (Pi.single j 1) o = tableZ i j o := by
  decide +kernel

theorem cast_eq (i j o : Fin (3 * 3)) : permanent3Polarization ℂ (Pi.single i 1) (Pi.single j 1) o =
    ((permanent3Polarization ℤ (Pi.single i 1) (Pi.single j 1) o : ℤ) : ℂ) := by
  simp only [permanent3Polarization, LinearMap.mk₂_apply]
  push_cast [Pi.single_apply]
  rfl

/-- The sixteen linear forms. -/
def formZ : Fin 16 → Fin 9 → ℤ := ![![1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![1, 1, 1, 1, 1, 1, -1, -1, -1],
    ![1, 1, 1, -1, -1, -1, 1, 1, 1],
    ![1, 1, 1, -1, -1, -1, -1, -1, -1],
    ![1, 1, -1, 1, 1, -1, 1, 1, -1],
    ![1, 1, -1, 1, 1, -1, -1, -1, 1],
    ![1, 1, -1, -1, -1, 1, 1, 1, -1],
    ![1, 1, -1, -1, -1, 1, -1, -1, 1],
    ![1, -1, 1, 1, -1, 1, 1, -1, 1],
    ![1, -1, 1, 1, -1, 1, -1, 1, -1],
    ![1, -1, 1, -1, 1, -1, 1, -1, 1],
    ![1, -1, 1, -1, 1, -1, -1, 1, -1],
    ![1, -1, -1, 1, -1, -1, 1, -1, -1],
    ![1, -1, -1, 1, -1, -1, -1, 1, 1],
    ![1, -1, -1, -1, 1, 1, 1, -1, -1],
    ![1, -1, -1, -1, 1, 1, -1, 1, 1]]

/-- The signed output factors. -/
def outZ : Fin 16 → Fin 9 → ℤ := ![![1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![-1, -1, -1, -1, -1, -1, 1, 1, 1],
    ![-1, -1, -1, 1, 1, 1, -1, -1, -1],
    ![1, 1, 1, -1, -1, -1, -1, -1, -1],
    ![-1, -1, 1, -1, -1, 1, -1, -1, 1],
    ![1, 1, -1, 1, 1, -1, -1, -1, 1],
    ![1, 1, -1, -1, -1, 1, 1, 1, -1],
    ![-1, -1, 1, 1, 1, -1, 1, 1, -1],
    ![-1, 1, -1, -1, 1, -1, -1, 1, -1],
    ![1, -1, 1, 1, -1, 1, -1, 1, -1],
    ![1, -1, 1, -1, 1, -1, 1, -1, 1],
    ![-1, 1, -1, 1, -1, 1, 1, -1, 1],
    ![1, -1, -1, 1, -1, -1, 1, -1, -1],
    ![-1, 1, 1, -1, 1, 1, 1, -1, -1],
    ![-1, 1, 1, 1, -1, -1, -1, 1, 1],
    ![1, -1, -1, -1, 1, 1, -1, 1, 1]]

set_option maxHeartbeats 4000000 in
theorem decomp : ∀ a b c, 16 * tableZ a b c = ∑ t, formZ t a * formZ t b * outZ t c := by
  decide +kernel

theorem rank_main  :
    OpenTanuki.bilinearRank (Catalogue.permanent3Polarization ℂ) ≤ 16 := by
  rw [OpenTanuki.bilinearRank_eq (Pi.basisFun ℂ _) (Pi.basisFun ℂ _) (Pi.basisFun ℂ _)]
  have hT : bilinearTensor (Pi.basisFun ℂ (Fin (3 * 3))) (Pi.basisFun ℂ (Fin (3 * 3))) (Pi.basisFun ℂ (Fin (3 * 3)))
      (permanent3Polarization ℂ) = fun i j o => ((tableZ i j o : ℤ) : ℂ) := by
    funext i j o
    simp only [bilinearTensor, Pi.basisFun_apply, Pi.basisFun_repr]
    rw [cast_eq, table_eq]
  rw [hT]
  exact tensorRank_le
    { a := fun t i => (formZ t i : ℂ)
      b := fun t j => (formZ t j : ℂ)
      c := fun t o => (outZ t o : ℂ) / 16
      coefficients := fun i j o => by
        have h := congrArg (fun z : ℤ => (z : ℂ)) (decomp i j o)
        push_cast at h
        rw [show (∑ t, (formZ t i : ℂ) * (formZ t j : ℂ) * ((outZ t o : ℂ) / 16)) =
            (∑ t, (formZ t i : ℂ) * (formZ t j : ℂ) * (outZ t o : ℂ)) / 16 by
          rw [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          ring, ← h]
        ring }

theorem main  :
    OpenTanuki.bilinearBorderRank (Catalogue.permanent3Polarization ℂ) ≤ 16 := by
  exact (OpenTanuki.bilinearBorderRank_le_bilinearRank _).trans ((rank_main ))

end Permanent3Polarization.R000106