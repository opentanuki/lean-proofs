import Catalogue.Maps.ReedSolomonGeneratorEncoding
import Mathlib.Algebra.Polynomial.RingDivision

/-! Systematic Reed-Solomon encoding: M001393 (Systematic Reed-Solomon encoding). -/

namespace Catalogue

/-- Systematic Reed-Solomon encoding: the message `u = ∑ i < k, u_i x^i` goes to the coefficients
`c_0, …, c_{n-1}` of `c := x^(n-k)u - (x^(n-k)u mod 𝔤)`, the multiple of the generator polynomial
`𝔤 := ∏ b ≤ i < b + n - k, (x - α^i)` whose coefficients of `x^(n-k), …, x^(n-1)` are the message,
where `α` has multiplicative order `n`. The record asks for a finite field and `k < n`; the
definition accepts every field and every `k`. -/
noncomputable def reedSolomonSystematicEncoding (n k b : ℕ) (K : Type*) [Field K] (α : K)
    (_hα : orderOf α = n) : (Fin k → K) →ₗ[K] (Fin n → K) :=
  let g := reedSolomonGenerator n k b α
  let toPoly : (Fin k → K) →ₗ[K] Polynomial K :=
    { toFun := fun u => ∑ i : Fin k, Polynomial.monomial i (u i)
      map_add' := fun u v => by simp [Finset.sum_add_distrib]
      map_smul' := fun c u => by simp [Finset.smul_sum, Polynomial.smul_monomial] }
  let shift : Polynomial K →ₗ[K] Polynomial K := LinearMap.mulLeft K (Polynomial.X ^ (n - k))
  LinearMap.pi fun j : Fin n => Polynomial.lcoeff K j ∘ₗ
    (shift - Polynomial.modByMonicHom g ∘ₗ shift) ∘ₗ toPoly

end Catalogue
