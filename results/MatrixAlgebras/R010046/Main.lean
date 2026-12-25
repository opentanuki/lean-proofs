import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.MatrixAlgebras

/-! Over every commutative ring with the strong rank condition, the multiplication of an `m × n` and
an `n × p` matrix has tensor rank at most `mnp`: the tensor `⟨m, n, p⟩` has a nonzero entry only at
the pairs of matrix units `(E_{ij}, E_{jk})`, and there are `mnp` of them. -/

namespace MatrixAlgebras.R010046

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the multiplication of an `m × n`
and an `n × p` matrix over `R` has tensor rank at most `m * n * p`. -/
theorem main (m n p : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (matrixMultiplication R m n p) ≤ m * n * p := by
  rw [matrixMultiplication, bilinearRank_tensorBilin]
  refine (tensorRank_le_card_of_support _
    (fun abc : Fin m × Fin n × Fin p => (finProdFinEquiv (abc.1, abc.2.1),
      finProdFinEquiv (abc.2.1, abc.2.2))) fun x y z h => ?_).trans_eq (by simp [mul_assoc])
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨b', c⟩, rfl⟩ := finProdFinEquiv.surjective y
  obtain ⟨⟨a', c'⟩, rfl⟩ := finProdFinEquiv.surjective z
  simp only [Tensor.matMul_apply] at h
  split_ifs at h with hh
  · obtain ⟨-, rfl, -⟩ := hh
    exact ⟨(a, b, c), rfl⟩
  · exact absurd rfl h

end MatrixAlgebras.R010046
