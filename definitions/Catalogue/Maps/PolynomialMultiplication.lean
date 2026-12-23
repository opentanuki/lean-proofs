import Catalogue.Basic
import OpenTanuki.Standard.Convolution

/-! Polynomial multiplication: M000020 (Polynomial multiplication). -/

namespace Catalogue

open OpenTanuki

/-- Polynomial multiplication of a polynomial with `m` coefficients by one with `n` coefficients,
the bilinear map whose output coefficient `k ≤ m + n - 2` is `w_k := ∑ i + j = k, u_i v_j`: the
tensor `Tensor.polyMul m n` of the library. -/
def polynomialMultiplication (m n : ℕ) (R : Type*) [CommRing R] :
    (Fin m → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin (m + n - 1) → R) :=
  tensorBilin (Tensor.polyMul m n)

end Catalogue
