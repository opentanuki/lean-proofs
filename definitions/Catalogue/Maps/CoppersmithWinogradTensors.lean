import Catalogue.Basic
import OpenTanuki.Tensor.PowerIndex

/-! The Kronecker powers of the Coppersmith-Winograd tensors: M001469 (Coppersmith-Winograd
tensors).

The Coppersmith-Winograd product on `R^{q+2}`, with coordinates `0, 1, …, q + 1`, is
`ψ(x, y)_0 := ∑ i = 1, …, q, x_i y_i + x_0 y_{q+1} + x_{q+1} y_0`,
`ψ(x, y)_i := x_0 y_i + x_i y_0` for `1 ≤ i ≤ q`, and `ψ(x, y)_{q+1} := x_0 y_0`. Its `N`-th
Kronecker power is the library's `Tensor.kronPow` of its coefficient tensor, whose coordinates are
the tuples in `{0, …, q + 1}^N` in lexicographic order. -/

namespace Catalogue

open OpenTanuki

/-- The coefficient tensor `T_{CW,q}` of the Coppersmith-Winograd product: the coefficient of
`x_i y_j` in `ψ(x, y)_k` is `1` for the triples `(i, i, 0)`, `(0, i, i)`, and `(i, 0, i)` with
`1 ≤ i ≤ q` and for `(0, q + 1, 0)`, `(q + 1, 0, 0)`, and `(0, 0, q + 1)`, and `0` otherwise. -/
def coppersmithWinogradTensor (q : ℕ) (R : Type*) [CommRing R] : Tensor (q + 2) (q + 2) (q + 2) R :=
  fun i j k =>
    if (k = 0 ∧ i = j ∧ 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ q) ∨ (i = 0 ∧ j = k ∧ 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ q) ∨
        (j = 0 ∧ i = k ∧ 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ q) ∨ (i = 0 ∧ (j : ℕ) = q + 1 ∧ k = 0) ∨
        ((i : ℕ) = q + 1 ∧ j = 0 ∧ k = 0) ∨ (i = 0 ∧ j = 0 ∧ (k : ℕ) = q + 1) then 1 else 0

/-- The `N`-th Kronecker power of the Coppersmith-Winograd product on `R^{q+2}`:
`z_k := ∑ i, j, (∏ t, τ_{i_t j_t k_t}) x_i y_j` for tuples `i, j, k ∈ {0, …, q + 1}^N` in
lexicographic order, where `τ` is the coefficient tensor `T_{CW,q}`. The record takes
`q, N ≥ 1`. -/
def coppersmithWinogradTensors (q N : ℕ) (R : Type*) [CommRing R] :
    (Fin ((q + 2) ^ N) → R) →ₗ[R] (Fin ((q + 2) ^ N) → R) →ₗ[R] (Fin ((q + 2) ^ N) → R) :=
  tensorBilin ((coppersmithWinogradTensor q R).kronPow N)

end Catalogue
