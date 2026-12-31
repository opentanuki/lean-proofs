import OpenTanuki.Bilinear.Substitution
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

/-! A bilinear map that contains the pair of forms `(u₁v₂ + u₂v₁, u₂v₂)` on two-dimensional
pieces of its arguments has rank at least three, over every field.

Two products cannot compute both forms. If they did, the determinant `D` of the two outputs'
coordinates would satisfy `D u₁v₁ = 0` and `D u₁v₂ = D u₂v₁ = ±δ` for each product, where `δ` is the
second coordinate of its output; since each product has rank one, `δ² = D² (u₁v₂)(u₂v₁) =
D² (u₁v₁)(u₂v₂) = 0`, so both outputs have second coordinate zero and cannot give `u₂v₂`. -/

namespace OpenTanuki

open Finset Module

variable {F : Type*} [Field F]
variable {M N P : Type*} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
  [AddCommGroup P] [Module F P]

private theorem false_of_sum_le_two {f : M →ₗ[F] N →ₗ[F] P} {x y : M} {x' y' : N}
    {φ ψ : P →ₗ[F] F} (h1 : φ (f x x') = 0) (h2 : φ (f x y') = 1) (h3 : φ (f y x') = 1)
    (h5 : ψ (f x x') = 0) (h6 : ψ (f x y') = 0) (h7 : ψ (f y x') = 0) (h8 : ψ (f y y') = 1)
    (k : ℕ) (hk : k ≤ 2) (a : Fin k → M →ₗ[F] F) (b : Fin k → N →ₗ[F] F) (c : Fin k → P)
    (h : ∀ u v, f u v = ∑ i, (a i u * b i v) • c i) : False := by
  have ev (χ : P →ₗ[F] F) (u : M) (v : N) : χ (f u v) = ∑ i, a i u * b i v * χ (c i) := by
    rw [h, map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  rw [ev] at h1 h2 h3 h5 h6 h7 h8
  interval_cases k
  · simp at h2
  · simp only [Fin.sum_univ_one] at h2 h6 h8
    have h10 : (1 : F) = 0 := by
      linear_combination (-(ψ (c 0) * (a 0 y * b 0 y'))) * h2 +
        (φ (c 0) * (a 0 y * b 0 y')) * h6 - h8
    exact one_ne_zero h10
  · simp only [Fin.sum_univ_two] at h1 h2 h3 h5 h6 h7 h8
    have hu0 : (φ (c 0) * ψ (c 1) - φ (c 1) * ψ (c 0)) * (a 0 x * b 0 x') = 0 := by
      linear_combination (ψ (c 1)) * h1 - (φ (c 1)) * h5
    have hv0 : (φ (c 0) * ψ (c 1) - φ (c 1) * ψ (c 0)) * (a 0 x * b 0 y') = ψ (c 1) := by
      linear_combination (ψ (c 1)) * h2 - (φ (c 1)) * h6
    have hw0 : (φ (c 0) * ψ (c 1) - φ (c 1) * ψ (c 0)) * (a 0 y * b 0 x') = ψ (c 1) := by
      linear_combination (ψ (c 1)) * h3 - (φ (c 1)) * h7
    have hu1 : (φ (c 0) * ψ (c 1) - φ (c 1) * ψ (c 0)) * (a 1 x * b 1 x') = 0 := by
      linear_combination (φ (c 0)) * h5 - (ψ (c 0)) * h1
    have hv1 : (φ (c 0) * ψ (c 1) - φ (c 1) * ψ (c 0)) * (a 1 x * b 1 y') = -ψ (c 0) := by
      linear_combination (φ (c 0)) * h6 - (ψ (c 0)) * h2
    have hw1 : (φ (c 0) * ψ (c 1) - φ (c 1) * ψ (c 0)) * (a 1 y * b 1 x') = -ψ (c 0) := by
      linear_combination (φ (c 0)) * h7 - (ψ (c 0)) * h3
    have hd1 : ψ (c 1) ^ 2 = 0 := by
      linear_combination (-ψ (c 1)) * hv0 -
        ((φ (c 0) * ψ (c 1) - φ (c 1) * ψ (c 0)) * (a 0 x * b 0 y')) * hw0 +
        ((φ (c 0) * ψ (c 1) - φ (c 1) * ψ (c 0)) * (a 0 y * b 0 y')) * hu0
    have hd0 : ψ (c 0) ^ 2 = 0 := by
      linear_combination ((φ (c 0) * ψ (c 1) - φ (c 1) * ψ (c 0)) * (a 1 y * b 1 y')) * hu1 -
        ((φ (c 0) * ψ (c 1) - φ (c 1) * ψ (c 0)) * (a 1 y * b 1 x')) * hv1 +
        (ψ (c 0)) * hw1
    rw [pow_eq_zero_iff two_ne_zero] at hd0 hd1
    rw [hd0, hd1] at h8
    simp at h8

/-- If `φ ∘ f` restricts to `u₁v₂ + u₂v₁` and `ψ ∘ f` to `u₂v₂` on `span {x, y} × span {x', y'}`
(in the coordinates of `x, y` and `x', y'`), then `f` has rank at least three. -/
theorem three_le_bilinearRank_of_forms [Module.Finite F M] [Module.Finite F N]
    [Module.Finite F P] (f : M →ₗ[F] N →ₗ[F] P) (x y : M) (x' y' : N) (φ ψ : P →ₗ[F] F)
    (h1 : φ (f x x') = 0) (h2 : φ (f x y') = 1) (h3 : φ (f y x') = 1)
    (h5 : ψ (f x x') = 0) (h6 : ψ (f x y') = 0) (h7 : ψ (f y x') = 0) (h8 : ψ (f y y') = 1) :
    3 ≤ bilinearRank f := by
  by_contra hlt
  obtain ⟨a, b, c, h⟩ := exists_bilinearRank_sum f
  exact false_of_sum_le_two h1 h2 h3 h5 h6 h7 h8 (bilinearRank f) (by omega) a b c h

end OpenTanuki
