import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.ToeplitzTimesDenseMatrixMultiplication

/-! Over every field, the product `TB` of an `n × n` Toeplitz matrix `T` and a dense `n × p` matrix
`B` has tensor rank at least `np`. The identity matrix, with `t_0 = 1` and all other diagonal values
`0`, is a left unit, so the values of the map span all `n × p` matrices. -/

namespace MatrixAlgebras.R010101

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, for positive `n`, the product of an `n × n` Toeplitz matrix over `F` and a
dense `n × p` matrix has tensor rank at least `n * p`: the Toeplitz matrix with the diagonal value
`t_0 = 1`, the coordinate `n - 1`, is the identity. -/
theorem main (n p : ℕ) (hn : 0 < n) (F : Type*) [Field F] :
    n * p ≤ bilinearRank (toeplitzTimesDenseMatrixMultiplication F n p) := by
  have h := finrank_le_bilinearRank_of_left_unit (toeplitzTimesDenseMatrixMultiplication F n p)
    (Pi.single ⟨n - 1, by omega⟩ 1) fun y => by
      have hI : (Matrix.of fun i j : Fin n =>
          (Pi.single (⟨n - 1, by omega⟩ : Fin (2 * n - 1)) (1 : F) : Fin (2 * n - 1) → F)
            ⟨i + (n - 1) - j, by omega⟩) = 1 := by
        ext i j
        simp only [Matrix.of_apply, Pi.single_apply, Fin.ext_iff, Matrix.one_apply]
        split_ifs <;> first | rfl | (exfalso; omega)
      simp only [toeplitzTimesDenseMatrixMultiplication, LinearMap.mk₂_apply, hI, Matrix.one_mul,
        vecOfMatrix_denseOfCoords]
  rwa [Module.finrank_fin_fun] at h

end MatrixAlgebras.R010101
