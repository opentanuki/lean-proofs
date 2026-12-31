import Catalogue.Trionions
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Catalogue.IntegerCertificate
import OpenTanuki.Catalogue.KoszulCertificate
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Analysis.Complex.Basic

/-! Over the complex numbers, trionion multiplication has tensor rank `4`. Let `s := i√2`, so that `s² = -2`.
In the basis `e_± = (1 ± V/s)/2`, `U` of the trionions the coordinates of a product are
`z_± = x_± y_± - 6 x_U y_U` and `z_U = ((1 - s)/2)(x_+ y_U + x_U y_-) + ((1 + s)/2)(x_- y_U + x_U y_+)`, and
the four products `(x_+ ± p x_U)(y_+ ± q y_U)` and `(x_- ± q x_U)(y_- ± p y_U)` with `p = s - 2`, `q = s + 2`,
`p q = -6`, give all three. The decomposition has entries in `ℤ[√-2]` after scaling the outputs by `8`, and it is
checked there and mapped to `ℂ`. A Koszul flattening has a `7 × 7` submatrix whose integer inverse has the scale
`-2`, so the border rank is at least `4`. -/

namespace Trionions.R000050
open OpenTanuki OpenTanuki.Phase1 Catalogue

/-- The structure constants of the trionions over the integers. -/
def table : Tensor 3 3 3 ℤ := ![![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![![0, 1, 0], ![-6, 0, 0], ![0, -2, 0]], ![![0, 0, 1], ![0, 2, 0], ![-2, 0, 0]]]

set_option maxHeartbeats 4000000 in
/-- Over every commutative ring the structure constants are the images of the integer table. -/
theorem tensor_cast (R : Type*) [CommRing R] (a b c : Fin 3) :
    Trionions.tensor R a b c = (table a b c : R) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [Trionions.tensor, Hypercomplex.tensorOfBilin, Trionions.product, table]

/-- The left factors over `ℤ[√-2]`. -/
def leftZ : Fin 4 → Fin 3 → Zsqrtd (-2) := ![![⟨1, 0⟩, ⟨-2, 1⟩, ⟨0, 1⟩], ![⟨1, 0⟩, ⟨2, -1⟩, ⟨0, 1⟩], ![⟨1, 0⟩, ⟨2, 1⟩, ⟨0, -1⟩], ![⟨1, 0⟩, ⟨-2, -1⟩, ⟨0, -1⟩]]

/-- The right factors over `ℤ[√-2]`. -/
def rightZ : Fin 4 → Fin 3 → Zsqrtd (-2) := ![![⟨1, 0⟩, ⟨2, 1⟩, ⟨0, 1⟩], ![⟨1, 0⟩, ⟨-2, -1⟩, ⟨0, 1⟩], ![⟨1, 0⟩, ⟨-2, 1⟩, ⟨0, -1⟩], ![⟨1, 0⟩, ⟨2, -1⟩, ⟨0, -1⟩]]

/-- Eight times the output factors over `ℤ[√-2]`. -/
def outZ : Fin 4 → Fin 3 → Zsqrtd (-2) := ![![⟨2, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩], ![⟨2, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩], ![⟨2, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩], ![⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩]]

theorem decomp : ∀ a b c : Fin 3, 8 * ((table a b c : ℤ) : Zsqrtd (-2)) =
    ∑ t, leftZ t a * rightZ t b * outZ t c := by
  decide +kernel

/-- The rows of the Koszul minor. -/
def rowsZ : Fin 7 → Fin 3 × Fin 3 := ![(2, 0), (2, 1), (1, 2), (0, 2), (1, 1), (1, 0), (2, 2)]

/-- The columns of the Koszul minor. -/
def colsZ : Fin 7 → (Fin 3 × Fin 3) × Fin 3 := ![((1, 2), 2), ((1, 2), 1), ((0, 2), 0), ((0, 1), 1), ((0, 1), 2), ((0, 2), 1), ((0, 2), 2)]

/-- The inverse of the Koszul minor up to the scale `-2`. -/
def invZ : Fin 7 → Fin 7 → ℤ := ![![0, 0, 0, 0, 0, -2, 0], ![-2, 0, 0, 1, -2, 0, 0], ![4, 0, 0, -1, 2, 0, 0], ![-4, 0, 0, 2, -2, 0, 0], ![0, 0, 2, 0, 0, 0, 0], ![0, 2, 0, 0, 0, 0, 0], ![-4, 0, 0, 2, -4, 0, 2]]

theorem koszul : ∀ x y, ∑ z, koszulRestrictedEntry table ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
    (rowsZ x) (colsZ z) * invZ z y = if x = y then (-2 : ℤ) else 0 := by
  decide +kernel

/-- The square root `i√2` of `-2` in `ℂ`. -/
theorem sqrt_neg_two : (Complex.I * (Real.sqrt 2 : ℂ)) * (Complex.I * (Real.sqrt 2 : ℂ)) = ((-2 : ℤ) : ℂ) := by
  have h : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  calc (Complex.I * (Real.sqrt 2 : ℂ)) * (Complex.I * (Real.sqrt 2 : ℂ))
      = (Complex.I * Complex.I) * ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) := by ring
    _ = ((-2 : ℤ) : ℂ) := by rw [Complex.I_mul_I, h]; norm_num

theorem main  :
    OpenTanuki.bilinearRank (Catalogue.trionionMultiplication ℂ) = 4 := by
  have e : OpenTanuki.bilinearRank (Catalogue.trionionMultiplication ℂ) =
      tensorRank (Trionions.tensor ℂ) := algebraRank_structAlg _
  have hT : Trionions.tensor ℂ = fun a b c => (table a b c : ℂ) := by
    funext a b c
    exact tensor_cast ℂ a b c
  rw [e, hT]
  let φ : Zsqrtd (-2) →+* ℂ := Zsqrtd.lift ⟨Complex.I * (Real.sqrt 2 : ℂ), sqrt_neg_two⟩
  have hup : tensorRank (fun a b c => (table a b c : ℂ)) ≤ 4 := tensorRank_le
    { a := fun t i => φ (leftZ t i)
      b := fun t j => φ (rightZ t j)
      c := fun t o => φ (outZ t o) / 8
      coefficients := fun i j o => by
        have h := congrArg φ (decomp i j o)
        simp only [map_sum, map_mul, map_intCast, map_ofNat] at h
        rw [show (∑ t, φ (leftZ t i) * φ (rightZ t j) * (φ (outZ t o) / 8)) =
            (∑ t, φ (leftZ t i) * φ (rightZ t j) * φ (outZ t o)) / 8 by
          rw [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          ring, ← h]
        ring }
  have hlow := le_borderRank_of_int_koszul ℂ table ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] rowsZ colsZ
    invZ (-2) koszul (by norm_num)
  have hb := borderRank_le_tensorRank (fun a b c => (table a b c : ℂ))
  change 7 ≤ 2 * _ at hlow
  omega

end Trionions.R000050