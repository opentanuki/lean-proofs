import Catalogue.Trionions
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Catalogue.KoszulCertificate
import Mathlib.Data.ZMod.Basic

/-! Over every field of characteristic `3`, trionion multiplication has tensor rank `4`. There `V² = -2 = 1`,
so the products `(x_0 + x_2)(y_0 + y_2)` and `(x_0 - x_2)(y_0 - y_2)` give the coordinates of `1` and `V`,
and `U² = -6 = 0`, so two products `(-x_0 - x_1 + x_2)(y_0 + y_1 + y_2)` and `(-x_0 + x_1 + x_2)(y_0 - y_1 + y_2)`
give the coordinate of `U`. A Koszul flattening has a `7 × 7` submatrix whose integer inverse has the scale
`-2`, prime to `3`, so the border rank is at least `4`. -/

namespace Trionions.R000052
open OpenTanuki OpenTanuki.Phase1 Catalogue

/-- The structure constants of the trionions over the integers. -/
def table : Tensor 3 3 3 ℤ := ![![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![![0, 1, 0], ![-6, 0, 0], ![0, -2, 0]], ![![0, 0, 1], ![0, 2, 0], ![-2, 0, 0]]]

set_option maxHeartbeats 4000000 in
/-- Over every commutative ring the structure constants are the images of the integer table. -/
theorem tensor_cast (R : Type*) [CommRing R] (a b c : Fin 3) :
    Trionions.tensor R a b c = (table a b c : R) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [Trionions.tensor, Hypercomplex.tensorOfBilin, Trionions.product, table]

/-- The left factors of the decomposition over `ZMod 3`. -/
def leftZ : Fin 4 → Fin 3 → ZMod 3 := ![![2, 2, 1], ![1, 0, 1], ![2, 1, 1], ![1, 0, 2]]

/-- The right factors of the decomposition over `ZMod 3`. -/
def rightZ : Fin 4 → Fin 3 → ZMod 3 := ![![1, 1, 1], ![1, 0, 1], ![1, 2, 1], ![1, 0, 2]]

/-- The output factors of the decomposition over `ZMod 3`. -/
def outZ : Fin 4 → Fin 3 → ZMod 3 := ![![0, 1, 0], ![2, 0, 2], ![0, 2, 0], ![2, 0, 1]]

theorem decomp : ∀ a b c : Fin 3, ((table a b c : ℤ) : ZMod 3) = ∑ t, leftZ t a * rightZ t b * outZ t c := by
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

theorem main (R : Type) [Field R] [CharP R 3] :
    OpenTanuki.bilinearRank (Catalogue.trionionMultiplication R) = 4 := by
  have e : OpenTanuki.bilinearRank (Catalogue.trionionMultiplication R) =
      tensorRank (Trionions.tensor R) := algebraRank_structAlg _
  have hT : Trionions.tensor R = fun a b c => (table a b c : R) := by
    funext a b c
    exact tensor_cast R a b c
  rw [e, hT]
  let φ : ZMod 3 →+* R := ZMod.castHom (dvd_refl 3) R
  have hup : tensorRank (fun a b c => (table a b c : R)) ≤ 4 := tensorRank_le
    { a := fun t i => φ (leftZ t i)
      b := fun t j => φ (rightZ t j)
      c := fun t o => φ (outZ t o)
      coefficients := fun i j o => by
        have h := congrArg φ (decomp i j o)
        simp only [map_sum, map_mul, map_intCast] at h
        exact h }
  have hd : ((-2 : ℤ) : R) ≠ 0 := by
    intro h
    have h' : φ ((-2 : ℤ) : ZMod 3) = 0 := by rw [map_intCast]; exact h
    rw [show ((-2 : ℤ) : ZMod 3) = 1 by decide, map_one] at h'
    exact one_ne_zero h'
  have hlow := le_borderRank_of_int_koszul R table ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] rowsZ colsZ
    invZ (-2) koszul hd
  have hb := borderRank_le_tensorRank (fun a b c => (table a b c : R))
  change 7 ≤ 2 * _ at hlow
  omega

end Trionions.R000052