import Catalogue.NortonSakumaAlgebra3a
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Catalogue.KoszulCertificate
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Analysis.Complex.Basic

/-! Over the real numbers, multiplication in the Norton-Sakuma algebra `3A` has tensor rank
at most `6`. The algebra is commutative, and its multiplication is
`x y = ∑_t ℓ_t(x) ℓ_t(y) c_t` for three linear forms permuted by the symmetry of the axes `a_{-1}, a_0, a_1` and a
complex conjugate pair, with coefficients in `ℚ(√-1391)`; over the reals the conjugate pair is replaced by three real products, as in Gauss multiplication of complex numbers, with coefficients in `ℚ(√1391)`; the
decomposition is checked over `ℤ[√1391]` after clearing denominators and mapped to ℝ.  -/

namespace NortonSakumaAlgebra3a.R004208
open OpenTanuki OpenTanuki.Phase1 Catalogue

/-- The structure constants of `3A` times `18432 = 2^11 · 3^2`. -/
def tableZ : Tensor 4 4 4 ℤ := ![![![18432, 0, 0, 0], ![1152, 1152, 576, -1215], ![1152, 576, 1152, -1215], ![4096, -2048, -2048, 2880]],
    ![![1152, 1152, 576, -1215], ![0, 18432, 0, 0], ![576, 1152, 1152, -1215], ![-2048, 4096, -2048, 2880]],
    ![![1152, 576, 1152, -1215], ![576, 1152, 1152, -1215], ![0, 0, 18432, 0], ![-2048, -2048, 4096, 2880]],
    ![![4096, -2048, -2048, 2880], ![-2048, 4096, -2048, 2880], ![-2048, -2048, 4096, 2880], ![0, 0, 0, 18432]]]

set_option maxHeartbeats 8000000 in
/-- The structure constants are the images of the integer table divided by `18432`. -/
theorem tensor_cast (a b c : Fin 4) : NortonSakumaAlgebra3a.tensor ℝ a b c = ((tableZ a b c : ℤ) : ℝ) / 18432 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num [NortonSakumaAlgebra3a.tensor, tableZ]

/-- The linear forms of the decomposition, scaled to `ℤ[√1391]`. -/
def leftZ : Fin 6 → Fin 4 → Zsqrtd (1391) := ![![⟨3, 0⟩, ⟨93, 0⟩, ⟨3, 0⟩, ⟨32, 0⟩],
    ![⟨93, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨32, 0⟩],
    ![⟨3, 0⟩, ⟨3, 0⟩, ⟨93, 0⟩, ⟨32, 0⟩],
    ![⟨-33, 0⟩, ⟨-33, 0⟩, ⟨-33, 0⟩, ⟨256, 0⟩],
    ![⟨0, -1⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, 0⟩],
    ![⟨-33, -1⟩, ⟨-33, -1⟩, ⟨-33, -1⟩, ⟨256, 0⟩]]

/-- The output vectors of the decomposition, scaled to `ℤ[√1391]`. -/
def outZ : Fin 6 → Fin 4 → Zsqrtd (1391) := ![![⟨-5475332096, 0⟩, ⟨158784630784, 0⟩, ⟨-5475332096, 0⟩, ⟨11549528640, 0⟩],
    ![⟨158784630784, 0⟩, ⟨-5475332096, 0⟩, ⟨-5475332096, 0⟩, ⟨11549528640, 0⟩],
    ![⟨-5475332096, 0⟩, ⟨-5475332096, 0⟩, ⟨158784630784, 0⟩, ⟨11549528640, 0⟩],
    ![⟨-2309905728, -493200576⟩, ⟨-2309905728, -493200576⟩, ⟨-2309905728, -493200576⟩, ⟨21113982045, 1020884715⟩],
    ![⟨2309905728, -493200576⟩, ⟨2309905728, -493200576⟩, ⟨2309905728, -493200576⟩, ⟨-21113982045, 1020884715⟩],
    ![⟨0, 493200576⟩, ⟨0, 493200576⟩, ⟨0, 493200576⟩, ⟨0, -1020884715⟩]]

set_option maxHeartbeats 4000000 in
theorem decomp : ∀ a b c : Fin 4, (76996857600 : Zsqrtd (1391)) * ((tableZ a b c : ℤ) : Zsqrtd (1391)) =
    ∑ t, leftZ t a * leftZ t b * outZ t c := by
  decide +kernel

theorem root_sq : (Real.sqrt 1391) * (Real.sqrt 1391) = ((1391 : ℤ) : ℝ) := by
  rw [Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem main [CharZero ℝ] :
    OpenTanuki.bilinearRank (Catalogue.nortonSakuma3aMultiplication ℝ) ≤ 6 := by
  have e : OpenTanuki.bilinearRank (Catalogue.nortonSakuma3aMultiplication ℝ) =
      tensorRank (NortonSakumaAlgebra3a.tensor ℝ) := algebraRank_structAlg _
  rw [e]
  let φ : Zsqrtd (1391) →+* ℝ := Zsqrtd.lift ⟨Real.sqrt 1391, root_sq⟩
  have hT : NortonSakumaAlgebra3a.tensor ℝ = fun a b c => ((tableZ a b c : ℤ) : ℝ) / 18432 := by
    funext a b c
    exact tensor_cast a b c
  have hup : tensorRank (fun a b c => ((tableZ a b c : ℤ) : ℝ) / 18432) ≤ 6 := tensorRank_le
    { a := fun t i => φ (leftZ t i)
      b := fun t j => φ (leftZ t j)
      c := fun t o => φ (outZ t o) / 1419206079283200
      coefficients := fun i j o => by
        have h := congrArg φ (decomp i j o)
        simp only [map_sum, map_mul, map_intCast, map_ofNat] at h
        rw [show (∑ t, φ (leftZ t i) * φ (leftZ t j) * (φ (outZ t o) / 1419206079283200)) =
            (∑ t, φ (leftZ t i) * φ (leftZ t j) * φ (outZ t o)) / 1419206079283200 by
          rw [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          ring, ← h]
        ring }
  rw [hT]
  exact hup.trans (by norm_num)

end NortonSakumaAlgebra3a.R004208