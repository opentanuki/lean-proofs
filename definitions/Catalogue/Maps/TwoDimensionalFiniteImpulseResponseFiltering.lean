import Catalogue.Basic

/-! Two-dimensional finite impulse response filtering: M001277 (Two-dimensional finite impulse
response filtering).

The taps `g_{k,l}` with `k < r` and `l < s`, the samples `d_{a,b}` with `a < m + r - 1` and
`b < n + s - 1`, and the outputs `y_{i,j}` with `i < m` and `j < n` are listed in row-major order
through `finProdFinEquiv`, and `y_{i,j} := ∑ k < r, ∑ l < s, d_{i+k, j+l} g_{k,l}`, so that the
coefficient of `g_{k,l} d_{a,b}` in `y_{i,j}` is `1` exactly when `a = i + k` and `b = j + l`. -/

namespace Catalogue

open OpenTanuki

/-- The coefficient tensor of two-dimensional filtering: the coefficient of `g_{k,l} d_{a,b}` in
`y_{i,j}` is `1` when `a = i + k` and `b = j + l`, and `0` otherwise, with all three in row-major
order. -/
def twoDimensionalFiniteImpulseResponseFilteringTensor (m n r s : ℕ) (R : Type*) [CommRing R] :
    Tensor (r * s) ((m + r - 1) * (n + s - 1)) (m * n) R :=
  fun kl ab ij =>
    if ((finProdFinEquiv.symm ab).1 : ℕ) = (finProdFinEquiv.symm ij).1 + (finProdFinEquiv.symm kl).1 ∧
        ((finProdFinEquiv.symm ab).2 : ℕ) = (finProdFinEquiv.symm ij).2 + (finProdFinEquiv.symm kl).2
      then 1 else 0

/-- Two-dimensional finite impulse response filtering, the bilinear map `(g, d) ↦ y` of an
`r × s` filter and an `(m + r - 1) × (n + s - 1)` tile with
`y_{i,j} := ∑ k < r, ∑ l < s, d_{i+k, j+l} g_{k,l}` for `i < m` and `j < n`, all in row-major
order. The definition also accepts sizes `0`, which the record excludes, and agrees with the record
for `m, n, r, s ≥ 1`. -/
def twoDimensionalFiniteImpulseResponseFiltering (m n r s : ℕ) (R : Type*) [CommRing R] :
    (Fin (r * s) → R) →ₗ[R] (Fin ((m + r - 1) * (n + s - 1)) → R) →ₗ[R] (Fin (m * n) → R) :=
  tensorBilin (twoDimensionalFiniteImpulseResponseFilteringTensor m n r s R)

end Catalogue
