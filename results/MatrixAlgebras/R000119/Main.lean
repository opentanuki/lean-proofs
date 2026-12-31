import Catalogue.MatrixAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Catalogue.MatMulCycle
import OpenTanuki.Standard.ExponentLowerBound

/-! For `n ≥ 1`, the product of an `m × n` and an `n × p` matrix has tensor rank at least `mp` over
every field: the bound for the cyclically rotated format, transported by the cyclic symmetry of
matrix multiplication. -/

namespace MatrixAlgebras.R000119
open OpenTanuki Catalogue

theorem main (R : Type) [Field R] (m n p : ℕ) (h_n : 1 ≤ n) :
    (m * p) ≤ OpenTanuki.bilinearRank (Catalogue.matrixMultiplication R m n p) := by
  rw [matrixMultiplication, Phase1.bilinearRank_tensorBilin]
  have h := Tensor.mul_le_tensorRank_matMul (F := R) (m := p) (n := m) (p := n) h_n
  rw [Tensor.tensorRank_matMul_cycle n p m, Tensor.tensorRank_matMul_cycle m n p] at h
  exact (Nat.mul_comm m p).trans_le h

end MatrixAlgebras.R000119