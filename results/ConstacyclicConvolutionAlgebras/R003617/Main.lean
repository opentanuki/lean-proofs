import OpenTanuki.Standard.Quotient

/-! Over every finite field `F` and for every length `n ≥ 1`, multiplication in `F[x]/(xⁿ + 1)` in
the monomial basis has tensor rank at most `n²`, by one term for each pair of coefficients. -/

namespace ConstacyclicConvolutionAlgebras.R003617

open OpenTanuki Polynomial

/-- Over every finite field, negacyclic convolution of length `n` has tensor rank at most `n²`. -/
theorem main (F : Type*) [Field F] [Finite F] (n : ℕ) (hn : 0 < n) :
    tensorRank (quotientTensor (X ^ n - C (-1) : F[X]) (monic_X_pow_sub_C (-1) hn.ne')) ≤ n ^ 2 := by
  have h := tensorRank_le_mul_left (quotientTensor (X ^ n - C (-1) : F[X]) (monic_X_pow_sub_C (-1) hn.ne'))
  exact h.trans (le_of_eq (by rw [natDegree_X_pow_sub_C, pow_two]))

end ConstacyclicConvolutionAlgebras.R003617
