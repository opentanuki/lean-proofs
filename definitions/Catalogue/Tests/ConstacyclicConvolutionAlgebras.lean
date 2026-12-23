import Catalogue.ConstacyclicConvolutionAlgebras

/-! Checks of the constacyclic convolution definitions against the records O000111, M000311,
M000042, and M000663, for `n = 3` and `c = 2` over `ℚ`. The values were computed outside Lean from
the records' formula `w_k = ∑ i ≤ k, u_i v_{k-i} + c ∑ k < i < n, u_i v_{n+k-i}`, and the inverse by
solving `M_u v = e_0`. -/

namespace Catalogue.Tests.ConstacyclicConvolutionAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-- The unit `c := 2`. -/
noncomputable abbrev c : ℚˣ := Units.mk0 2 two_ne_zero

noncomputable abbrev b : Basis (Fin 3) ℚ (ConstacyclicConvolutionAlgebras 3 ℚ c) :=
  ConstacyclicConvolutionAlgebras.basis 3 ℚ c

/-- The class `x` of the variable. -/
noncomputable abbrev x : ConstacyclicConvolutionAlgebras 3 ℚ c := AdjoinRoot.root _

theorem x_cubed : x ^ 3 = 2 := by
  have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 3 - Polynomial.C ((c : ℚˣ) : ℚ))
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h
  rw [show AdjoinRoot.of _ ((c : ℚˣ) : ℚ) = 2 from map_ofNat _ 2] at h
  linear_combination h

theorem basis_apply (i : Fin 3) : b i = x ^ (i : ℕ) :=
  monicQuotientBasis_apply _ _ _ _ i

theorem b0 : b 0 = 1 := by rw [basis_apply, Fin.val_zero, pow_zero]

theorem b1 : b 1 = x := by rw [basis_apply, Fin.val_one, pow_one]

theorem b2 : b 2 = x ^ 2 := by rw [basis_apply, Fin.val_two]

/-- The element with integer coordinates `c₀, c₁, c₂` is `c₀ + c₁ x + c₂ x^2`. -/
theorem elem (c₀ c₁ c₂ : ℤ) :
    b.equivFun.symm ![(c₀ : ℚ), c₁, c₂] =
      (c₀ : ConstacyclicConvolutionAlgebras 3 ℚ c) + c₁ * x + c₂ * x ^ 2 := by
  rw [Basis.equivFun_symm_apply, Fin.sum_univ_three, b0, b1, b2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Algebra.smul_def, mul_one, map_intCast]

theorem repr_elem (v : Fin 3 → ℚ) : b.repr (b.equivFun.symm v) = v := by
  funext i
  rw [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

/-! Products of basis elements: `x^i x^j = x^(i+j)` for `i + j < 3` and `c x^(i+j-3)`
otherwise. -/

example : b 1 * b 1 = b 2 := by
  rw [b1, b2]
  ring

example : b 1 * b 2 = 2 * b 0 := by
  rw [b0, b1, b2]
  linear_combination x_cubed

example : b 2 * b 2 = 2 * b 1 := by
  rw [b1, b2]
  linear_combination x * x_cubed

/-! Multiplication: `(1 + 2x - x^2)(3 - x + 2x^2) = 13 + x - 3x^2`. -/

example : constacyclicConvolution 3 ℚ c (b.equivFun.symm ![1, 2, -1])
    (b.equivFun.symm ![3, -1, 2]) = b.equivFun.symm ![13, 1, -3] := by
  have h := elem 1 2 (-1)
  have h' := elem 3 (-1) 2
  have h'' := elem 13 1 (-3)
  push_cast at h h' h''
  rw [constacyclicConvolution, LinearMap.mul_apply', h, h', h'']
  linear_combination (5 - 2 * x) * x_cubed

/-! Squaring: the coordinates of the square of `1 + 2x - x^2` are `(-7, 6, 2)`. -/

example : (fun k => eval ![1, 2, -1] (constacyclicConvolutionSquaring 3 ℚ c k)) =
    ![-7, 6, 2] := by
  have hsq : b.equivFun.symm ![1, 2, -1] * b.equivFun.symm ![1, 2, -1] =
      b.equivFun.symm ![-7, 6, 2] := by
    have h := elem 1 2 (-1)
    have h' := elem (-7) 6 2
    push_cast at h h'
    rw [h, h']
    linear_combination (x - 4) * x_cubed
  funext k
  have e := eval_diagonalPolynomial b b (LinearMap.mul ℚ (ConstacyclicConvolutionAlgebras 3 ℚ c))
    (b.equivFun.symm ![1, 2, -1]) k
  rw [repr_elem, LinearMap.mul_apply', hsq, repr_elem] at e
  exact e

/-! The inverse of `-1 - 3x + 3x^2`, whose norm is `±1`, is `-19 - 15x - 12x^2`. -/

example :
    let P := mulMatrixPolynomial b
    let N := P.adjugate.mulVec fun o => C (b.repr 1 o)
    (∀ k, constacyclicConvolutionInverse 3 ℚ c k =
        algebraMap _ (StraightLine.Division.RatFun 3 ℚ) (N k) / algebraMap _ _ P.det) ∧
      aeval (![-1, -3, 3] : Fin 3 → ℚ) P.det ≠ 0 ∧
      ∀ k, aeval (![-1, -3, 3] : Fin 3 → ℚ) (N k) =
        aeval (![-1, -3, 3] : Fin 3 → ℚ) P.det * ![-19, -15, -12] k := by
  have hinv : b.equivFun.symm ![-1, -3, 3] * b.equivFun.symm ![-19, -15, -12] = 1 := by
    have h := elem (-1) (-3) 3
    have h' := elem (-19) (-15) (-12)
    push_cast at h h'
    rw [h, h']
    linear_combination (-36 * x - 9) * x_cubed
  have h := inverseRational_spec b _ _ hinv (by rw [mul_comm]; exact hinv)
  rw [repr_elem, repr_elem] at h
  exact h

end Catalogue.Tests.ConstacyclicConvolutionAlgebras
