import Catalogue.Maps.TwoCrossProductsWithACommonVector
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Catalogue.IntegerCertificate
import OpenTanuki.Catalogue.KoszulCertificate
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Analysis.Complex.Basic

/-! Over the complex numbers, the pair of cross products `(u × v, u × w)` has tensor rank `9`.
For the upper bound, the nine products use the linear forms in `u` given by the nine points of the
Hesse configuration, `(0, 1, -ζ)`, `(-ζ, 0, 1)` and `(1, -ζ, 0)` for the three cube roots of unity
`ζ`, which lie by threes on twelve lines; the other factors lie in `ℚ(√-3)`, and the decomposition is
checked exactly in `ℤ[√-3]` after scaling by `7056`, then mapped to `ℂ` with `√-3 ↦ i√3`. For the lower
bound, the Koszul flattening of the tensor with the three coordinates of `u` is an `18 × 18` matrix
with an integer inverse up to the factor `2`, so `18 ≤ 2 r` for the border rank `r`. -/

namespace TwoCrossProductsWithACommonVector.R003349
open OpenTanuki Catalogue

/-- The coordinate tensor of `(u, (v, w)) ↦ (u × v, u × w)`. -/
def T : Tensor 3 6 6 ℤ :=
  ![![![0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, -1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, -1, 0]],
    ![![0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, -1],
      ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0]],
    ![![0, 1, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0],
      ![0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 0, 0]]]

theorem tensor_eq (R : Type) [Field R] :
    bilinearTensor (Pi.basisFun R (Fin 3)) (Pi.basisFun R (Fin 6)) (Pi.basisFun R (Fin 6))
      (twoCrossProductsWithACommonVector R) = fun i j o => (T i j o : R) := by
  funext i j o
  simp only [bilinearTensor, Pi.basisFun_apply, Pi.basisFun_repr]
  fin_cases i <;> fin_cases j <;> fin_cases o <;>
    simp [twoCrossProductsWithACommonVector, T, cross_apply]

/-- The factors in `u`, scaled into `ℤ[√-3]`. -/
def leftZ : Fin 9 → Fin 3 → Zsqrtd (-3) :=
  ![![⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩],
    ![⟨0, 0⟩, ⟨2, 0⟩, ⟨1, -1⟩],
    ![⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 1⟩],
    ![⟨-1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩],
    ![⟨1, -1⟩, ⟨0, 0⟩, ⟨2, 0⟩],
    ![⟨1, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩],
    ![⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩],
    ![⟨2, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩],
    ![⟨2, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩]]

/-- The factors in `(v, w)`, scaled into `ℤ[√-3]`. -/
def rightZ : Fin 9 → Fin 6 → Zsqrtd (-3) :=
  ![![⟨-1, 1⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 1⟩, ⟨-1, 1⟩, ⟨-1, 1⟩],
    ![⟨-2, -2⟩, ⟨-3, -3⟩, ⟨6, 0⟩, ⟨-6, 2⟩, ⟨4, 0⟩, ⟨-2, 2⟩],
    ![⟨2, -2⟩, ⟨3, 3⟩, ⟨3, -3⟩, ⟨-6, -2⟩, ⟨-4, 0⟩, ⟨2, 2⟩],
    ![⟨3, -3⟩, ⟨2, 2⟩, ⟨3, -3⟩, ⟨2, 2⟩, ⟨6, -2⟩, ⟨2, 2⟩],
    ![⟨-9, -3⟩, ⟨0, 4⟩, ⟨0, 6⟩, ⟨6, -2⟩, ⟨12, 0⟩, ⟨-6, -2⟩],
    ![⟨-9, 3⟩, ⟨-6, 2⟩, ⟨0, -6⟩, ⟨0, -4⟩, ⟨6, 6⟩, ⟨6, 2⟩],
    ![⟨-3, 0⟩, ⟨-3, 0⟩, ⟨1, -1⟩, ⟨1, -1⟩, ⟨1, -1⟩, ⟨-3, -1⟩],
    ![⟨-6, 0⟩, ⟨3, -3⟩, ⟨-4, 0⟩, ⟨2, -2⟩, ⟨2, 2⟩, ⟨0, 4⟩],
    ![⟨-9, 3⟩, ⟨9, 3⟩, ⟨6, 2⟩, ⟨0, -4⟩, ⟨-6, 2⟩, ⟨6, -6⟩]]

/-- The output factors, scaled into `ℤ[√-3]`. -/
def outZ : Fin 9 → Fin 6 → Zsqrtd (-3) :=
  ![![⟨576, -48⟩, ⟨48, 192⟩, ⟨48, 192⟩, ⟨-48, -192⟩, ⟨-396, 180⟩, ⟨-396, 180⟩],
    ![⟨144, -12⟩, ⟨-78, -18⟩, ⟨66, -30⟩, ⟨-12, -48⟩, ⟨-18, -72⟩, ⟨117, 27⟩],
    ![⟨90, 66⟩, ⟨78, 18⟩, ⟨-12, -48⟩, ⟨66, -30⟩, ⟨18, 72⟩, ⟨99, -45⟩],
    ![⟨-132, 60⟩, ⟨180, 132⟩, ⟨-132, 60⟩, ⟨-234, -54⟩, ⟨132, -60⟩, ⟨-234, -54⟩],
    ![⟨-18, 26⟩, ⟨-66, 30⟩, ⟨48, -4⟩, ⟨-72, 6⟩, ⟨30, 22⟩, ⟨45, 33⟩],
    ![⟨30, 22⟩, ⟨-78, -18⟩, ⟨-48, 4⟩, ⟨-27, 39⟩, ⟨-18, 26⟩, ⟨-45, -33⟩],
    ![⟨-48, -192⟩, ⟨-48, -192⟩, ⟨-576, 48⟩, ⟨396, -180⟩, ⟨396, -180⟩, ⟨48, 192⟩],
    ![⟨-12, -48⟩, ⟨78, 18⟩, ⟨90, 66⟩, ⟨99, -45⟩, ⟨18, 72⟩, ⟨66, -30⟩],
    ![⟨18, -26⟩, ⟨-48, 4⟩, ⟨66, -30⟩, ⟨72, -6⟩, ⟨-45, -33⟩, ⟨-30, -22⟩]]

set_option maxHeartbeats 4000000 in
/-- `7056` times the tensor is the sum of the nine terms in `ℤ[√-3]`. -/
theorem decomp : ∀ (i : Fin 3) (j o : Fin 6), 7056 * ((T i j o : ℤ) : Zsqrtd (-3)) =
    ∑ t, leftZ t i * rightZ t j * outZ t o := by
  decide +kernel

/-- The rows of the Koszul flattening. -/
def rowsZ : Fin 18 → Fin 3 × Fin 6 :=
  ![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5)]

/-- The columns of the Koszul flattening. -/
def colsZ : Fin 18 → (Fin 3 × Fin 3) × Fin 6 :=
  ![((0, 1), 0), ((0, 1), 1), ((0, 1), 2), ((0, 1), 3), ((0, 1), 4), ((0, 1), 5), ((0, 2), 0), ((0, 2), 1), ((0, 2), 2), ((0, 2), 3), ((0, 2), 4), ((0, 2), 5), ((1, 2), 0), ((1, 2), 1), ((1, 2), 2), ((1, 2), 3), ((1, 2), 4), ((1, 2), 5)]

/-- An integer inverse of the flattening up to the factor `2`. -/
def invZ : Fin 18 → Fin 18 → ℤ :=
  ![![0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1],
    ![0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0],
    ![0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0],
    ![1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0]]

set_option maxHeartbeats 4000000 in
/-- The flattening times `invZ` is `2` times the identity. -/
theorem koszul : ∀ x y : Fin 18, ∑ z, koszulRestrictedEntry T ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
    (rowsZ x) (colsZ z) * invZ z y = if x = y then 2 else 0 := by
  decide +kernel

/-- The square root `i√3` of `-3` in `ℂ`. -/
theorem sqrt_neg_three : (Complex.I * (Real.sqrt 3 : ℂ)) * (Complex.I * (Real.sqrt 3 : ℂ)) =
    ((-3 : ℤ) : ℂ) := by
  have h : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  calc (Complex.I * (Real.sqrt 3 : ℂ)) * (Complex.I * (Real.sqrt 3 : ℂ))
      = (Complex.I * Complex.I) * ((Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ)) := by ring
    _ = ((-3 : ℤ) : ℂ) := by rw [Complex.I_mul_I, h]; norm_num

theorem main  :
    OpenTanuki.bilinearRank (Catalogue.twoCrossProductsWithACommonVector ℂ) = 9 := by
  rw [bilinearRank_eq (Pi.basisFun ℂ (Fin 3)) (Pi.basisFun ℂ (Fin 6)) (Pi.basisFun ℂ (Fin 6)),
    tensor_eq]
  let φ : Zsqrtd (-3) →+* ℂ := Zsqrtd.lift ⟨Complex.I * (Real.sqrt 3 : ℂ), sqrt_neg_three⟩
  have hup : tensorRank (fun i j o => (T i j o : ℂ)) ≤ 9 := tensorRank_le
    { a := fun t i => φ (leftZ t i)
      b := fun t j => φ (rightZ t j)
      c := fun t o => φ (outZ t o) / 7056
      coefficients := fun i j o => by
        have h := congrArg φ (decomp i j o)
        simp only [map_sum, map_mul, map_intCast, map_ofNat] at h
        rw [show (∑ t, φ (leftZ t i) * φ (rightZ t j) * (φ (outZ t o) / 7056)) =
            (∑ t, φ (leftZ t i) * φ (rightZ t j) * φ (outZ t o)) / 7056 by
          rw [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          ring, ← h]
        field_simp }
  have hlow := le_borderRank_of_int_koszul ℂ T ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] rowsZ colsZ
    invZ (2) koszul (by norm_num)
  have hb := borderRank_le_tensorRank (fun i j o => (T i j o : ℂ))
  change 18 ≤ 2 * _ at hlow
  omega

end TwoCrossProductsWithACommonVector.R003349