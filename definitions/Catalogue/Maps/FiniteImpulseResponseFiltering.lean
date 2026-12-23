import Catalogue.Basic

/-! Finite impulse response filtering: M001276 (Finite impulse response filtering).

For the taps `g_0, …, g_{r-1}` of a filter and the samples `d_0, …, d_{m+r-2}`, the outputs are
`y_i := ∑ k < r, d_{i+k} g_k` for `0 ≤ i < m`, so that the coefficient of `g_k d_e` in `y_i` is
`1` exactly when `e = i + k`. -/

namespace Catalogue

open OpenTanuki

/-- The coefficient tensor of finite impulse response filtering: the coefficient of `g_k d_e` in
the output `y_i` is `1` when `e = i + k` and `0` otherwise. -/
def finiteImpulseResponseFilteringTensor (m r : ℕ) (R : Type*) [CommRing R] :
    Tensor r (m + r - 1) m R :=
  fun k e i => if (e : ℕ) = i + k then 1 else 0

/-- Finite impulse response filtering `F(m, r)`, the bilinear map `(g, d) ↦ y` of the taps
`g_0, …, g_{r-1}` and the samples `d_0, …, d_{m+r-2}` with `y_i := ∑ k < r, d_{i+k} g_k` for
`0 ≤ i < m`. The definition also accepts `m = 0` or `r = 0`, which the record excludes, and agrees
with the record for `m, r ≥ 1`. -/
def finiteImpulseResponseFiltering (m r : ℕ) (R : Type*) [CommRing R] :
    (Fin r → R) →ₗ[R] (Fin (m + r - 1) → R) →ₗ[R] (Fin m → R) :=
  tensorBilin (finiteImpulseResponseFilteringTensor m r R)

end Catalogue
