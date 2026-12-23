import Catalogue.Basic

/-! Reed-Solomon syndromes: M001394 (Reed-Solomon syndromes). -/

namespace Catalogue

/-- The Reed-Solomon syndromes of a received word `r = ∑ i < n, r_i x^i`: its values
`S_j := r(α^(b+j)) = ∑ i < n, r_i α^((b+j)i)` at the roots `α^b, …, α^(b+n-k-1)` of the generator
polynomial, for `j < n - k`, where `α` has multiplicative order `n`. The record asks for a finite
field; the definition accepts every field. -/
def reedSolomonSyndromes (n k b : ℕ) (K : Type*) [Field K] (α : K) (_hα : orderOf α = n) :
    (Fin n → K) →ₗ[K] (Fin (n - k) → K) :=
  (Matrix.of fun (j : Fin (n - k)) (i : Fin n) => α ^ ((b + j) * i)).mulVecLin

end Catalogue
