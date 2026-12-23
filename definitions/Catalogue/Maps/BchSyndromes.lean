import Catalogue.Support.PolynomialCrypto

/-! BCH syndromes: M001396 (BCH syndromes). -/

namespace Catalogue

/-- The BCH syndromes of a received word `r = ∑ i < n, r_i x^i` over `K`: the values
`S_j := r(α^(b+j)) = ∑ i < n, r_i α^((b+j)i)` in `L := K[y]/(h)` for `j ≤ δ - 2`, each written in
the basis `1, y, …, y^(e-1)` of `L` (for `h` monic of degree `e`, given by `h.degree ≤ e` and
`h.coeff e = 1`); coordinate `t` of `S_j` has index `e j + t`. The record's `K` is finite, `h` is
irreducible, `α` has multiplicative order `n`, and the record has a dimension `k` and asks for
`δ ≥ 2`; the definition accepts every field and every `δ` (for `δ ≤ 1` there are no syndromes) and
does not take `k`, on which the syndromes do not depend. -/
noncomputable def bchSyndromes (n e : ℕ) (K : Type*) [Field K] (h : Polynomial K)
    (hdeg : h.degree ≤ e) (hcoeff : h.coeff e = 1) (α : AdjoinRoot h) (b δ : ℕ) :
    (Fin n → K) →ₗ[K] (Fin ((δ - 1) * e) → K) :=
  LinearMap.pi fun o : Fin ((δ - 1) * e) =>
    (monicQuotientBasis h e hdeg hcoeff).coord (finProdFinEquiv.symm o).2 ∘ₗ
      Fintype.linearCombination K fun i : Fin n => (α ^ (b + (finProdFinEquiv.symm o).1)) ^ (i : ℕ)

end Catalogue
