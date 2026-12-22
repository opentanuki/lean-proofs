import OpenTanuki.Algebra.AlderStrassen
import OpenTanuki.Algebra.Wedderburn
import Mathlib.RingTheory.SimpleRing.Matrix

/-! The Alder–Strassen bound for the simple algebra of `n × n` matrices: the multiplication of
two `n × n` matrices has tensor rank at least `2n² − 1` over every field. -/

namespace MatrixAlgebras.AlderStrassen

open OpenTanuki

/-- Over every field, the matrix multiplication tensor `⟨n, n, n⟩` has rank at least
`2n² − 1`. -/
theorem main (F : Type*) [Field F] (n : ℕ) :
    (2 * n ^ 2 - 1 : ℤ) ≤ tensorRank (Tensor.matMul n n n : Tensor _ _ _ F) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have h := algebraRank_alderStrassen_simple F (Matrix (Fin n) (Fin n) F)
    rw [algebraRank_matrix_eq, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self,
      mul_one] at h
    have hpos : 1 ≤ 2 * (n * n) := by nlinarith
    have hz : ((2 * (n * n) - 1 : ℕ) : ℤ) ≤ tensorRank (Tensor.matMul n n n : Tensor _ _ _ F) :=
      Nat.cast_le.mpr h
    rw [Nat.cast_sub hpos] at hz
    push_cast at hz
    nlinarith

end MatrixAlgebras.AlderStrassen
