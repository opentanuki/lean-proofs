import Catalogue.Maps.ZeroDiagonalSkewSymmetricTimesDenseMatrixMultiplication
import OpenTanuki.Catalogue.IntegerCertificate
import OpenTanuki.Catalogue.KoszulCertificate
import OpenTanuki.Bilinear.Quantities

/-! Over a field of characteristic `0`, the product `C = KB` of a zero-diagonal skew-symmetric
`3 × 3` matrix `K` and a dense `3 × 3` matrix `B` has border rank `14`. Column by column it is the
cross product `k × b_l` with the vector `k` of `K`. The fourteen products use the seven linear forms
`k_1, k_2, k_3, k_1 + k_2, k_1 + k_3, k_2 + k_3, k_1 + k_2 + k_3` of `K`, each twice, and the
rational decomposition is checked exactly after scaling by `16`. For the lower bound, the Koszul
flattening of the tensor (with all three coordinates of `K`) is a `27 × 27` matrix with an integer
inverse up to the factor `-8`; so `27 ≤ 2 r` for the border rank `r`, and the border rank is at least `14`. Border
rank is at most tensor rank, which gives the upper bound. -/

namespace StructuredMatrixProducts.R002851
open OpenTanuki Catalogue

/-- The coordinate tensor of the map over the integers. -/
def tensorZ : Tensor (3 * (3 - 1) / 2) (3 * 3) (3 * 3) ℤ := fun i j o =>
  structuredProduct .skew .dense 3 3 3 (Fin.cast (MatrixShape.dim_skew 3).symm i)
    (Fin.cast (MatrixShape.dim_dense 3 3).symm j) o

/-- The factors of `K`: each of the seven linear forms twice. -/
def leftZ : Fin 14 → Fin (3 * (3 - 1) / 2) → ℤ :=
  ![![1, 0, 0],
    ![1, 0, 0],
    ![0, 1, 0],
    ![0, 1, 0],
    ![0, 0, 1],
    ![0, 0, 1],
    ![1, 1, 0],
    ![1, 1, 0],
    ![1, 0, 1],
    ![1, 0, 1],
    ![0, 1, 1],
    ![0, 1, 1],
    ![1, 1, 1],
    ![1, 1, 1]]

/-- The factors of `B`. -/
def rightZ : Fin 14 → Fin (3 * 3) → ℤ :=
  ![![1, 2, -2, -1, -2, 0, 1, 2, 0],
    ![-1, -2, -2, 3, -2, 0, -1, -2, 0],
    ![1, 2, 0, 0, 0, 0, -1, 2, 0],
    ![0, 0, 2, 0, 0, -2, -1, 2, 2],
    ![0, 0, 0, -1, -2, 0, 0, 0, 2],
    ![-1, 2, 0, 2, 0, 0, -1, 2, 0],
    ![1, 2, -2, 0, 0, 2, 1, 2, 0],
    ![1, 2, -6, 0, 0, 6, 1, 2, 0],
    ![0, 0, 0, 1, 2, 0, -1, -2, 0],
    ![1, -2, 0, -1, 2, 0, 0, 0, 0],
    ![-1, 2, 0, 0, 0, 0, -1, 2, 0],
    ![0, 0, 0, 0, 0, -1, 0, 0, 1],
    ![-1, 2, 0, 0, 0, 2, 0, 0, 0],
    ![0, 0, 0, 0, 0, 2, -1, -2, 0]]

/-- The output factors, scaled by `16`. -/
def outZ : Fin 14 → Fin (3 * 3) → ℤ :=
  ![![-4, -2, -4, 0, -2, 6, 0, -2, -2],
    ![4, -2, 0, 0, 2, 2, 0, -2, -2],
    ![-8, 0, -4, 8, 0, 4, -8, -4, 0],
    ![0, 4, 4, 0, 0, 0, 0, 4, -4],
    ![0, 4, -4, 0, 0, 8, 0, 4, -4],
    ![0, 0, 0, 0, 4, 4, -8, 0, -4],
    ![12, -2, 4, -12, 0, -6, 0, -2, -2],
    ![-4, 2, 0, 4, 0, 2, 0, 2, 2],
    ![0, 4, -4, 0, -4, 4, 0, 0, 0],
    ![0, 0, 0, 0, 4, 4, 0, -4, -4],
    ![0, 0, 0, -8, 0, -4, 8, 0, 4],
    ![0, -8, 8, 0, 0, 0, 0, -8, 8],
    ![0, 0, 0, 8, 0, 4, 0, -4, -4],
    ![0, -4, 4, -8, 0, -4, 0, 0, 0]]

set_option maxHeartbeats 4000000 in
/-- Sixteen times the tensor is the sum of the fourteen integer terms. -/
theorem decomp : ∀ (i : Fin (3 * (3 - 1) / 2)) (j : Fin (3 * 3)) (o : Fin (3 * 3)),
    16 * tensorZ i j o = ∑ t, leftZ t i * rightZ t j * outZ t o := by
  decide +kernel

/-- Over a field of characteristic `0` the tensor rank is at most `14`. -/
theorem upper (F : Type) [Field F] [CharZero F] :
    tensorRank (fun i j o => (tensorZ i j o : F)) ≤ 14 :=
  tensorRank_le
    { a := fun t i => (leftZ t i : F)
      b := fun t j => (rightZ t j : F)
      c := fun t o => (16 : F)⁻¹ * (outZ t o : F)
      coefficients := fun i j o => by
        have h := congrArg (fun z : ℤ => (z : F)) (decomp i j o)
        simp only [Int.cast_mul, Int.cast_sum, Int.cast_ofNat] at h
        have h16 : (16 : F) ≠ 0 := by norm_num
        have e : ∀ t, (leftZ t i : F) * (rightZ t j : F) * ((16 : F)⁻¹ * (outZ t o : F)) =
            (16 : F)⁻¹ * ((leftZ t i : F) * (rightZ t j : F) * (outZ t o : F)) := fun t => by ring
        rw [Finset.sum_congr rfl (fun t _ => e t), ← Finset.mul_sum, ← h, ← mul_assoc,
          inv_mul_cancel₀ h16, one_mul] }

/-- The linear forms of the Koszul flattening: the three coordinates of `K`. -/
def kM : Fin 3 → Fin (3 * (3 - 1) / 2) → ℤ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

/-- The rows of the Koszul flattening. -/
def kRows : Fin 27 → Fin 3 × Fin (3 * 3) :=
  ![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8)]

/-- The columns of the Koszul flattening. -/
def kCols : Fin 27 → (Fin 3 × Fin 3) × Fin (3 * 3) :=
  ![((0, 1), 0), ((0, 1), 1), ((0, 1), 2), ((0, 1), 3), ((0, 1), 4), ((0, 1), 5), ((0, 1), 6), ((0, 1), 7), ((0, 1), 8), ((0, 2), 0), ((0, 2), 1), ((0, 2), 2), ((0, 2), 3), ((0, 2), 4), ((0, 2), 5), ((0, 2), 6), ((0, 2), 7), ((0, 2), 8), ((1, 2), 0), ((1, 2), 1), ((1, 2), 2), ((1, 2), 3), ((1, 2), 4), ((1, 2), 5), ((1, 2), 6), ((1, 2), 7), ((1, 2), 8)]

/-- An integer inverse of the flattening up to the factor `-8`. -/
def kB : Fin 27 → Fin 27 → ℤ :=
  ![![0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0]]

set_option maxHeartbeats 4000000 in
/-- The flattening times `kB` is `-8` times the identity. -/
theorem kcert : ∀ x y : Fin 27, ∑ z, koszulRestrictedEntry tensorZ kM (kRows x) (kCols z) * kB z y =
    if x = y then -8 else 0 := by
  decide +kernel

/-- Over a field of characteristic `0` the border rank is at least `14`. -/
theorem lower (F : Type) [Field F] [CharZero F] :
    14 ≤ borderRank (fun i j o => (tensorZ i j o : F)) := by
  have h := le_borderRank_of_int_koszul F tensorZ kM kRows kCols kB (-8) kcert (by norm_num)
  omega

theorem main (R : Type) [Field R] [CharZero R] :
    OpenTanuki.bilinearBorderRank (Catalogue.zeroDiagonalSkewSymmetricTimesDenseMatrixMultiplication R 3 3) = 14 := by
  rw [bilinearBorderRank_eq (Pi.basisFun R _) (Pi.basisFun R _) (Pi.basisFun R _),
    bilinearTensor_zeroDiagonalSkewSymmetricTimesDenseMatrixMultiplication, ← structuredProduct_cast]
  have hup := upper R
  have hlow := lower R
  have hle := borderRank_le_tensorRank (fun i j o => (tensorZ i j o : R))
  change borderRank (fun i j o => (tensorZ i j o : R)) = 14
  omega

end StructuredMatrixProducts.R002851