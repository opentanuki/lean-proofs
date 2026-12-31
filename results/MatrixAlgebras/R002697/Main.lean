import Catalogue.Maps.DiagonalPlusSkewTimesDenseMatrixMultiplication
import OpenTanuki.Catalogue.IntegerCertificate
import OpenTanuki.Bilinear.Quantities

/-! Border rank is at most tensor rank, so the following bound on the tensor rank bounds the border rank. The product `C = W B` of a diagonal-plus-skew `3 × 3` matrix `W` and a dense `3 × 3` matrix `B` has
tensor rank at most `18` over every field. For every column `l` of `B` and every pair `i < j`, the product
`w_ij (b_il + b_jl)` enters `c_il` with sign `+1` and `c_jl` with sign `-1`, and the remaining terms of `c_il`
form the single product `(w_ii - ∑_{j > i} w_ij + ∑_{j < i} w_ji) b_il`. Each column takes
`6` products. -/

namespace MatrixAlgebras.R002697
open OpenTanuki Catalogue

/-- The coordinate tensor of the map over the integers. -/
def tensorZ : Tensor (3 * (3 + 1) / 2) (3 * 3) (3 * 3) ℤ := fun i j o =>
  structuredProduct .diagSkew .dense 3 3 3 (Fin.cast (MatrixShape.dim_diagSkew 3).symm i)
    (Fin.cast (MatrixShape.dim_dense 3 3).symm j) o

/-- The factors of `W` in the decomposition. -/
def leftZ : Fin 18 → Fin (3 * (3 + 1) / 2) → ℤ :=
  ![![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0], ![1, -1, -1, 0, 0, 0], ![0, 1, 0, 1, -1, 0], ![0, 0, 1, 0, 1, 1], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0], ![1, -1, -1, 0, 0, 0], ![0, 1, 0, 1, -1, 0], ![0, 0, 1, 0, 1, 1], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0], ![1, -1, -1, 0, 0, 0], ![0, 1, 0, 1, -1, 0], ![0, 0, 1, 0, 1, 1]]

/-- The factors of `B` in the decomposition. -/
def rightZ : Fin 18 → Fin (3 * 3) → ℤ :=
  ![![1, 0, 0, 1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 1, 0, 0, 1, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 1, 0, 0, 1, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 1, 0, 0, 1, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 1, 0, 0, 1, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 1, 0, 0, 1], ![0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1]]

/-- The output factors in the decomposition. -/
def outZ : Fin 18 → Fin (3 * 3) → ℤ :=
  ![![1, 0, 0, -1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 1, 0, 0, -1, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 1, 0, 0, -1, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 1, 0, 0, -1, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 1, 0, 0, -1, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 1, 0, 0, -1], ![0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1]]

set_option maxHeartbeats 4000000 in
/-- The integer decomposition with `18` terms. -/
theorem decomp (i : Fin (3 * (3 + 1) / 2)) (j : Fin (3 * 3)) (o : Fin (3 * 3)) :
    tensorZ i j o = ∑ t, leftZ t i * rightZ t j * outZ t o := by
  revert i j o
  decide +kernel

/-- Over every field the rank is at most `18`. -/
theorem rank_le (F : Type) [Field F] :
    bilinearRank (diagonalPlusSkewTimesDenseMatrixMultiplication F 3 3) ≤ 18 := by
  rw [bilinearRank_eq (Pi.basisFun F _) (Pi.basisFun F _) (Pi.basisFun F _),
    bilinearTensor_diagonalPlusSkewTimesDenseMatrixMultiplication, ← structuredProduct_cast]
  exact tensorRank_le_of_int F tensorZ leftZ rightZ outZ decomp

theorem rank_main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 3) :
    OpenTanuki.bilinearRank (Catalogue.diagonalPlusSkewTimesDenseMatrixMultiplication R 3 3) ≤ 18 := by
  have _hc := hcard
  exact rank_le R

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 3) :
    OpenTanuki.bilinearBorderRank (Catalogue.diagonalPlusSkewTimesDenseMatrixMultiplication R 3 3) ≤ 18 := by
  exact (OpenTanuki.bilinearBorderRank_le_bilinearRank _).trans ((rank_main R hcard))

end MatrixAlgebras.R002697