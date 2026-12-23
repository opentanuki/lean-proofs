import Catalogue.NtruConvolutionRings

/-! Checks of the NTRU definitions against the records O000384, M001386, and M001387. With `n = 5`
and the power of two `q = 2048`, the cyclic convolution `c_k = ∑ i, a_i b_{(k - i) mod 5}` of
`a = (1000, 1, 0, 3, 2)` and `b = (3, 0, 1, 2, 5)` is `(3008, 11, 1019, 2020, 5008)`, which is
`(960, 11, 1019, 2020, 912)` modulo `2048`. With `n = 5` and the prime `q = 3`, the element
`x + x^2 + x^3 + x^4` is its own inverse. These values were computed outside Lean. -/

namespace Catalogue.Tests.NtruConvolutionRings

open Catalogue OpenTanuki MvPolynomial Module

/-- The class `x` of the variable. -/
noncomputable abbrev x (q : ℕ) : NtruConvolutionRings 5 q := AdjoinRoot.root _

theorem x_five (q : ℕ) : x q ^ 5 = 1 := by
  have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 5 - 1 : Polynomial (ZMod q))
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one] at h
  linear_combination h

theorem q_eq_zero (q : ℕ) : (q : NtruConvolutionRings 5 q) = 0 := by
  rw [← map_natCast (algebraMap (ZMod q) (NtruConvolutionRings 5 q)), ZMod.natCast_self, map_zero]

theorem basis_apply (q : ℕ) (i : Fin 5) : NtruConvolutionRings.basis 5 q i = x q ^ (i : ℕ) :=
  monicQuotientBasis_apply _ _ _ _ i

/-! The products of basis elements wrap around: `x^3 x^4 = x^2`. -/

example : NtruConvolutionRings.basis 5 2048 3 * NtruConvolutionRings.basis 5 2048 4 =
    NtruConvolutionRings.basis 5 2048 2 := by
  rw [basis_apply, basis_apply, basis_apply, show ((3 : Fin 5) : ℕ) = 3 from rfl,
    show ((4 : Fin 5) : ℕ) = 4 from rfl, show ((2 : Fin 5) : ℕ) = 2 from rfl, ← pow_add]
  linear_combination (x 2048 ^ 2) * x_five 2048

/-! Multiplication modulo `x^5 - 1` and `2048`. -/

example : ntruRingMultiplication 5 2048
    (1000 + x 2048 + 3 * x 2048 ^ 3 + 2 * x 2048 ^ 4) (3 + x 2048 ^ 2 + 2 * x 2048 ^ 3 +
      5 * x 2048 ^ 4) =
      960 + 11 * x 2048 + 1019 * x 2048 ^ 2 + 2020 * x 2048 ^ 3 + 912 * x 2048 ^ 4 := by
  rw [ntruRingMultiplication, LinearMap.mul_apply']
  have h := q_eq_zero 2048
  push_cast at h
  linear_combination (10 * x 2048 ^ 3 + 19 * x 2048 ^ 2 + 8 * x 2048 + 8) * x_five 2048 +
    (2 * x 2048 ^ 4 + 1) * h

/-! The inverse over `ZMod 3`: `x + x^2 + x^3 + x^4` is its own inverse. -/

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

theorem elem (c : Fin 5 → ZMod 3) :
    (NtruConvolutionRings.basis 5 3).equivFun.symm c =
      ∑ i : Fin 5, algebraMap (ZMod 3) (NtruConvolutionRings 5 3) (c i) * x 3 ^ (i : ℕ) := by
  rw [Basis.equivFun_symm_apply]
  simp only [basis_apply, Algebra.smul_def]

theorem repr_elem (c : Fin 5 → ZMod 3) :
    (NtruConvolutionRings.basis 5 3).repr ((NtruConvolutionRings.basis 5 3).equivFun.symm c) =
      c := by
  funext i
  rw [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

example :
    let b := NtruConvolutionRings.basis 5 3
    let P := mulMatrixPolynomial b
    let N := P.adjugate.mulVec fun o => C (b.repr 1 o)
    (∀ k, ntruRingInverse 5 3 k =
        algebraMap _ (StraightLine.Division.RatFun 5 (ZMod 3)) (N k) / algebraMap _ _ P.det) ∧
      aeval (![0, 1, 1, 1, 1] : Fin 5 → ZMod 3) P.det ≠ 0 ∧
      ∀ k, aeval (![0, 1, 1, 1, 1] : Fin 5 → ZMod 3) (N k) =
        aeval (![0, 1, 1, 1, 1] : Fin 5 → ZMod 3) P.det * ![0, 1, 1, 1, 1] k := by
  intro b P N
  have hinv : b.equivFun.symm ![0, 1, 1, 1, 1] * b.equivFun.symm ![0, 1, 1, 1, 1] = 1 := by
    rw [elem]
    simp [Fin.sum_univ_five]
    have h := q_eq_zero 3
    push_cast at h
    linear_combination (x 3 ^ 3 + 2 * x 3 ^ 2 + 3 * x 3 + 4) * x_five 3 +
      (x 3 ^ 4 + x 3 ^ 3 + x 3 ^ 2 + x 3 + 1) * h
  have h := inverseRational_spec b _ _ hinv hinv
  rw [repr_elem] at h
  exact h

end Catalogue.Tests.NtruConvolutionRings
