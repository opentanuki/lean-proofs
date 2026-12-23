import Catalogue.Basic
import OpenTanuki.Standard.CoppersmithWinograd
import OpenTanuki.Tensor.PowerIndex

/-! The Kronecker powers of the little Coppersmith-Winograd tensors: M000340 (Little
Coppersmith-Winograd tensors).

The little Coppersmith-Winograd product on `R^{q+1}`, with coordinates `0, 1, …, q`, is
`φ(x, y)_0 := ∑ i = 1, …, q, x_i y_i` and `φ(x, y)_i := x_0 y_i + x_i y_0` for `1 ≤ i ≤ q`. Its
coefficient tensor `T_{cw,q}` is the library's `Tensor.coppersmithWinograd q`, and its `N`-th
Kronecker power is the library's `Tensor.kronPow`, whose coordinates are the tuples in
`{0, …, q}^N` in lexicographic order (`Tensor.powerIndex`). -/

namespace Catalogue

open OpenTanuki

/-- The `N`-th Kronecker power of the little Coppersmith-Winograd product on `R^{q+1}`:
`z_k := ∑ i, j, (∏ t, τ_{i_t j_t k_t}) x_i y_j` for tuples `i, j, k ∈ {0, …, q}^N` in
lexicographic order, where `τ` is the coefficient tensor of `φ`. The record takes `q, N ≥ 1`. -/
def littleCoppersmithWinogradTensors (q N : ℕ) (R : Type*) [CommRing R] :
    (Fin ((q + 1) ^ N) → R) →ₗ[R] (Fin ((q + 1) ^ N) → R) →ₗ[R] (Fin ((q + 1) ^ N) → R) :=
  tensorBilin ((Tensor.coppersmithWinograd q : Tensor (q + 1) (q + 1) (q + 1) R).kronPow N)

end Catalogue
