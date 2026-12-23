import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! M001263 (Discrete cosine transform I), a real linear map on sequences `x_0, …, x_{n-1}`. For `n ≥ 2` and `0 ≤ k < n`, the coefficient `X_k` samples cosines at the integer points
`0, …, n - 1`, with the two endpoint terms halved:
`X_k := (x_0 + (-1)^k x_{n-1})/2 + ∑ j = 1, …, n - 2, x_j cos(πjk/(n - 1))`.
Sequences are vectors `Fin n → ℝ`. -/

namespace Catalogue

/-- The type-I discrete cosine transform of length `n ≥ 2` over the real numbers:
`X_k := (x_0 + (-1)^k x_{n-1})/2 + ∑ j = 1, …, n - 2, x_j cos(πjk/(n - 1))` for `0 ≤ k < n`. -/
noncomputable def discreteCosineTransformI (n : ℕ) (hn : 2 ≤ n) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun x k := (x ⟨0, by omega⟩ + (-1) ^ (k : ℕ) * x ⟨n - 1, by omega⟩) / 2 +
    ∑ j ∈ Finset.univ.filter (fun j : Fin n => 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ n - 2),
      x j * Real.cos (Real.pi * j * k / (n - 1))
  map_add' x y := funext fun k => by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c x := funext fun k => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ => by ring

end Catalogue
