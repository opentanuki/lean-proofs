import OpenTanuki.Standard.MatrixMultiplication
import OpenTanuki.Tensor.Rank
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The exponent of matrix multiplication over a field `F`. Let `R(n)` denote the rank of the
tensor `⟨n, n, n⟩`. The exponent `ω(F)` is the infimum of the real numbers `τ` such that
`R(n) ≤ C n ^ τ` for some constant `C` and every `n ≥ 1`. Upper bounds on `ω` come from
decompositions and degenerations of matrix multiplication tensors. -/

namespace OpenTanuki

/-- The exponents `τ` with `R(n) ≤ C n ^ τ` for some constant `C` and every `n ≥ 1`. -/
def MatMulExponentBound (F : Type*) [Field F] (τ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    (tensorRank (Tensor.matMul n n n : Tensor (n * n) (n * n) (n * n) F) : ℝ) ≤ C * (n : ℝ) ^ τ

/-- The exponent of matrix multiplication over `F`. -/
noncomputable def matMulExponent (F : Type*) [Field F] : ℝ := sInf {τ | MatMulExponentBound F τ}

end OpenTanuki
