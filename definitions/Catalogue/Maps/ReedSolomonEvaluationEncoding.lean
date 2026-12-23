import Catalogue.Basic

/-! Reed-Solomon encoding by evaluation: M001391 (Reed-Solomon encoding by evaluation). -/

namespace Catalogue

/-- Reed-Solomon encoding by evaluation at the distinct points `α_1, …, α_n` of the field `K`
(here `α 0, …, α (n - 1)`): the message `u = ∑ i < k, u_i x^i` goes to the codeword
`c_j := u(α_j) = ∑ i < k, u_i α_j^i`, the product of the `n × k` Vandermonde matrix with `u`. The
record's field is finite with at least `n` elements and `k ≤ n`; the definition accepts every
field and `k`. -/
def reedSolomonEvaluationEncoding (n k : ℕ) (K : Type*) [Field K] (α : Fin n → K)
    (_hα : Function.Injective α) : (Fin k → K) →ₗ[K] (Fin n → K) :=
  (Matrix.of fun (j : Fin n) (i : Fin k) => α j ^ (i : ℕ)).mulVecLin

end Catalogue
