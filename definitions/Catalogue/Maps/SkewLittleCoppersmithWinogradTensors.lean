import Catalogue.Basic
import OpenTanuki.Tensor.PowerIndex

/-! The Kronecker powers of the skew little Coppersmith-Winograd tensors: M000341 (Skew little
Coppersmith-Winograd tensors).

For even `q` and `h := q/2`, the skew little Coppersmith-Winograd product on `R^{q+1}`, with
coordinates `0, 1, …, q`, is `φ(x, y)_0 := ∑ i = 1, …, h, (x_i y_{i+h} - x_{i+h} y_i)` and
`φ(x, y)_i := x_0 y_i + x_i y_0` for `1 ≤ i ≤ q`. Its `N`-th Kronecker power is the library's
`Tensor.kronPow` of its coefficient tensor, whose coordinates are the tuples in `{0, …, q}^N` in
lexicographic order. -/

namespace Catalogue

open OpenTanuki

/-- The coefficient tensor `T_{skewcw,q}` of the skew little Coppersmith-Winograd product: the
coefficient of `x_i y_j` in `φ(x, y)_k` is `1` for `(0, i, i)` and `(i, 0, i)` with `1 ≤ i ≤ q`,
`1` for `(i, i + h, 0)` and `-1` for `(i + h, i, 0)` with `1 ≤ i ≤ h := q/2`, and `0`
otherwise. -/
def skewLittleCoppersmithWinogradTensor (q : ℕ) (R : Type*) [CommRing R] :
    Tensor (q + 1) (q + 1) (q + 1) R :=
  fun i j k =>
    if (i = 0 ∧ j = k ∧ j ≠ 0) ∨ (j = 0 ∧ i = k ∧ i ≠ 0) then 1
    else if k = 0 ∧ 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ q / 2 ∧ (j : ℕ) = i + q / 2 then 1
    else if k = 0 ∧ 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ q / 2 ∧ (i : ℕ) = j + q / 2 then -1
    else 0

/-- The `N`-th Kronecker power of the skew little Coppersmith-Winograd product on `R^{q+1}` for
even `q`: `z_k := ∑ i, j, (∏ t, τ_{i_t j_t k_t}) x_i y_j` for tuples `i, j, k ∈ {0, …, q}^N` in
lexicographic order, where `τ` is the coefficient tensor `T_{skewcw,q}`. The record takes
`q, N ≥ 1`. -/
def skewLittleCoppersmithWinogradTensors (q N : ℕ) (_hq : Even q) (R : Type*) [CommRing R] :
    (Fin ((q + 1) ^ N) → R) →ₗ[R] (Fin ((q + 1) ^ N) → R) →ₗ[R] (Fin ((q + 1) ^ N) → R) :=
  tensorBilin ((skewLittleCoppersmithWinogradTensor q R).kronPow N)

end Catalogue
