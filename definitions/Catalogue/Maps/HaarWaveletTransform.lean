import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Pi

/-! The Haar wavelet transform: M001274 (Haar wavelet transform).

A real sequence `x_0, …, x_{2^m - 1}` is a vector `Fin (2^m) → ℝ`. The approximation coefficients
`a^{(l)}_t` and the detail coefficients `d^{(l)}_t` of level `l` are sequences `ℕ → ℝ`, of which
only the indices `t < 2^{m-l}` are used: `a^{(0)}` is `x` extended by zero, and for `1 ≤ l ≤ m`,
`a^{(l)}_t := (a^{(l-1)}_{2t} + a^{(l-1)}_{2t+1})/√2` and
`d^{(l)}_t := (a^{(l-1)}_{2t} - a^{(l-1)}_{2t+1})/√2`. The output lists `a^{(m)}_0` and then
`d^{(m)}, d^{(m-1)}, …, d^{(1)}`, each in increasing order of its index, so that the output of
index `p ≥ 1` is `d^{(m-q)}_{p - 2^q}` for `q := ⌊log_2 p⌋`. -/

namespace Catalogue

/-- The approximation coefficients `a^{(l)}` of the Haar wavelet transform of a sequence of length
`2^m`: `a^{(0)}_t := x_t` for `t < 2^m` and `0` otherwise, and
`a^{(l+1)}_t := (a^{(l)}_{2t} + a^{(l)}_{2t+1})/√2`. -/
noncomputable def haarApproximation (m : ℕ) : ℕ → (Fin (2 ^ m) → ℝ) →ₗ[ℝ] (ℕ → ℝ)
  | 0 => LinearMap.pi fun t => if h : t < 2 ^ m then LinearMap.proj ⟨t, h⟩ else 0
  | l + 1 => (Real.sqrt 2)⁻¹ • (LinearMap.funLeft ℝ ℝ (fun t => 2 * t) +
      LinearMap.funLeft ℝ ℝ (fun t => 2 * t + 1)) ∘ₗ haarApproximation m l

/-- The detail coefficients `d^{(l)}_t := (a^{(l-1)}_{2t} - a^{(l-1)}_{2t+1})/√2` of level
`1 ≤ l ≤ m` of the Haar wavelet transform of a sequence of length `2^m`. -/
noncomputable def haarDetail (m l : ℕ) : (Fin (2 ^ m) → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
  (Real.sqrt 2)⁻¹ • (LinearMap.funLeft ℝ ℝ (fun t => 2 * t) -
    LinearMap.funLeft ℝ ℝ (fun t => 2 * t + 1)) ∘ₗ haarApproximation m (l - 1)

/-- The Haar wavelet transform with `m` levels of a real sequence of length `2^m`: the output
`a^{(m)}_0, d^{(m)}, d^{(m-1)}, …, d^{(1)}`, whose entry of index `p ≥ 1` is
`d^{(m-q)}_{p - 2^q}` for `q := ⌊log_2 p⌋`. -/
noncomputable def haarWaveletTransform (m : ℕ) : (Fin (2 ^ m) → ℝ) →ₗ[ℝ] (Fin (2 ^ m) → ℝ) :=
  LinearMap.pi fun p => if (p : ℕ) = 0 then LinearMap.proj 0 ∘ₗ haarApproximation m m
    else LinearMap.proj ((p : ℕ) - 2 ^ Nat.log 2 p) ∘ₗ haarDetail m (m - Nat.log 2 p)

end Catalogue
