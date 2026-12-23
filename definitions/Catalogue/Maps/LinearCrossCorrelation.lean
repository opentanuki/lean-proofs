import Catalogue.Basic

/-! Linear cross-correlation: M001275 (Linear cross-correlation).

For sequences `x_0, …, x_{m-1}` and `y_0, …, y_{n-1}`, and `y_i := 0` for `i < 0`
and `i ≥ n`, the correlation at the lag `l` is `c_l := ∑ i < m, x_i y_{i+l}` for
`1 - m ≤ l ≤ n - 1`. The output coordinate of index `o < m + n - 1` is `c_l` for the lag
`l = o - (m - 1)`, so that the coefficient of `x_i y_j` in it is `1` exactly when
`j + (m - 1) = i + o`. -/

namespace Catalogue

open OpenTanuki

/-- The coefficient tensor of linear cross-correlation: the coefficient of `x_i y_j` in the
output of index `o`, the lag `o - (m - 1)`, is `1` when `j + (m - 1) = i + o` and `0` otherwise. -/
def linearCrossCorrelationTensor (m n : ℕ) (R : Type*) [CommRing R] :
    Tensor m n (m + n - 1) R :=
  fun i j o => if (j : ℕ) + (m - 1) = i + o then 1 else 0

/-- Linear cross-correlation `(x, y) ↦ c` of sequences of lengths `m` and `n`:
`c_l := ∑ i < m, x_i y_{i+l}` for the lags `1 - m ≤ l ≤ n - 1`, listed in increasing order. The
definition accepts all lengths, including `0`, which the record excludes, and agrees with the
record for `m, n ≥ 1`. -/
def linearCrossCorrelation (m n : ℕ) (R : Type*) [CommRing R] :
    (Fin m → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin (m + n - 1) → R) :=
  tensorBilin (linearCrossCorrelationTensor m n R)

end Catalogue
