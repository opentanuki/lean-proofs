import Catalogue.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-! The elementary symmetric polynomial: M001464 (Elementary symmetric polynomial). -/

namespace Catalogue

open MvPolynomial

/-- The elementary symmetric polynomial `e_{n,k}(a) := ∑_{i₁ < ⋯ < i_k} a_{i₁} ⋯ a_{i_k}` of
degree `k` in the `n` variables `a_1, …, a_n`, Mathlib's `esymm`. The record assumes
`1 ≤ k ≤ n`; the definition is more general, giving `1` for `k = 0` and `0` for `k > n`, and
agrees with the record under its conditions. -/
noncomputable def elementarySymmetricPolynomial (n k : ℕ) (R : Type*) [CommRing R] :
    Fin 1 → MvPolynomial (Fin n) R :=
  fun _ => esymm (Fin n) R k

end Catalogue
