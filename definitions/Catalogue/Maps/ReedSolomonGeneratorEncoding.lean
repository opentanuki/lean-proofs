import Catalogue.Support.PolynomialCrypto

/-! Reed-Solomon encoding by the generator polynomial: M001392 (Reed-Solomon encoding by the
generator polynomial). -/

namespace Catalogue

/-- The generator polynomial `𝔤 := ∏ b ≤ i < b + n - k, (x - α^i)` of the Reed-Solomon code of
length `n` and dimension `k` with first root `α^b`. -/
noncomputable def reedSolomonGenerator (n k b : ℕ) {K : Type*} [Field K] (α : K) :
    Polynomial K :=
  ∏ i ∈ Finset.Ico b (b + n - k), (Polynomial.X - Polynomial.C (α ^ i))

/-- Reed-Solomon encoding by the generator polynomial: the message `u = ∑ i < k, u_i x^i` goes to
the coefficients `c_j := ∑ i + l = j, u_i 𝔤_l`, `j < n`, of `u𝔤`, where `α` has multiplicative
order `n` and `𝔤 := ∏ b ≤ i < b + n - k, (x - α^i)`. The record's field is finite and `k < n`. -/
noncomputable def reedSolomonGeneratorEncoding (n k b : ℕ) (K : Type*) [Field K] (α : K)
    (_hα : orderOf α = n) : (Fin k → K) →ₗ[K] (Fin n → K) :=
  polyMulEncoding (reedSolomonGenerator n k b α) k n

end Catalogue
