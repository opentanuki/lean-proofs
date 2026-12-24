import Catalogue.FiniteChainRings

/-! Checks of the definitions of the records O000954 (Finite chain rings), M003108 (Finite chain
ring multiplication), M003109 (Finite chain ring squaring), M003110 (Finite chain ring norm),
M003111 (Finite chain ring trace), and M003123 (Finite chain ring addition). The expected values were computed outside Lean from the records'
formulas, for two chain rings of characteristic `4`:

* `S[x]/(x^2 + 2)` over the Galois ring `S = (ℤ/4)[y]/(y^2 + y + 1)`, with basis `1, y, x, yx`
  (indices `0, 1, 2, 3`), in which `(yx)^2 = y^2 x^2 = (-1 - y)(-2) = 2 + 2y`;
* `(ℤ/4)[x]/(x^2 + 2)`, the case `r = 1` with `f = y`, with basis `1, x`, in which
  `(a + bx)^2 = (a^2 - 2b^2) + 2ab x`, the norm is `det [[a, -2b], [b, a]] = a^2 + 2b^2`, and the
  traces of `1` and `x` are `2` and `0`. -/

namespace Catalogue.Tests.FiniteChainRings

open Catalogue OpenTanuki MvPolynomial Module

/-! The ring with residue field `𝔽_4` and ramification index two. -/

/-- The polynomial `f := y^2 + y + 1` over `ℤ/4`. -/
noncomputable abbrev f : Polynomial (ZMod (2 ^ 2)) := Polynomial.X ^ 2 + Polynomial.X + 1

theorem f_degree : f.degree ≤ 2 := by
  unfold f
  compute_degree!

theorem f_coeff : f.coeff 2 = 1 := by
  simp [f, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]

/-- The Eisenstein polynomial `g := x^2 + 2` over `S`. -/
noncomputable abbrev g : Polynomial (AdjoinRoot f) := Polynomial.X ^ 2 + Polynomial.C 2

theorem g_degree : g.degree ≤ 2 := by
  unfold g
  compute_degree!

theorem g_coeff : g.coeff 2 = 1 := by
  simp [g, Polynomial.coeff_X_pow]

/-- The image `Y` of the class of `y` in the chain ring, and the class `x` of the variable. -/
noncomputable abbrev Y : FiniteChainRings 2 2 f g := algebraMap (AdjoinRoot f) _ (AdjoinRoot.root f)
noncomputable abbrev x : FiniteChainRings 2 2 f g := AdjoinRoot.root g

theorem Y_sq : Y ^ 2 = -Y - 1 := by
  have h := AdjoinRoot.eval₂_root f
  simp only [f, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_one] at h
  have h' := congrArg (algebraMap (AdjoinRoot f) (FiniteChainRings 2 2 f g)) h
  simp only [map_add, map_pow, map_one, map_zero] at h'
  linear_combination h'

theorem x_sq : x ^ 2 = -2 := by
  have h := AdjoinRoot.eval₂_root g
  simp only [g, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h
  have e : (AdjoinRoot.of g) 2 = 2 := map_ofNat _ 2
  rw [e] at h
  linear_combination h

/-- The element of index `2 b + a` of the basis is `y^a x^b`. -/
theorem basis_apply' (a b : Fin 2) :
    FiniteChainRings.basis 2 2 2 2 f g f_degree f_coeff g_degree g_coeff (finProdFinEquiv (b, a)) =
      Y ^ (a : ℕ) * x ^ (b : ℕ) := by
  rw [FiniteChainRings.basis_apply, monicQuotientBasis_apply, monicQuotientBasis_apply,
    Algebra.smul_def, map_pow]

/-- The index of `yx` is `3`, of `1` is `0`, and of `y` is `1`. -/
example : (finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)) : Fin (2 * 2)) = 3 ∧
    (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)) : Fin (2 * 2)) = 0 ∧
    (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)) : Fin (2 * 2)) = 1 := by
  decide

/-- The square of the basis element `yx` is `2 + 2y`. -/
example :
    finiteChainRingMultiplication 2 2 f g
        (FiniteChainRings.basis 2 2 2 2 f g f_degree f_coeff g_degree g_coeff (finProdFinEquiv (1, 1)))
        (FiniteChainRings.basis 2 2 2 2 f g f_degree f_coeff g_degree g_coeff (finProdFinEquiv (1, 1))) =
      2 * FiniteChainRings.basis 2 2 2 2 f g f_degree f_coeff g_degree g_coeff (finProdFinEquiv (0, 0)) +
        2 * FiniteChainRings.basis 2 2 2 2 f g f_degree f_coeff g_degree g_coeff
          (finProdFinEquiv (0, 1)) := by
  simp only [finiteChainRingMultiplication, LinearMap.mul_apply', basis_apply', Fin.val_zero,
    Fin.val_one, pow_zero, pow_one, mul_one]
  linear_combination x ^ 2 * Y_sq + (-Y - 1) * x_sq

/-! The ring `(ℤ/4)[x]/(x^2 + 2)`, with `f₁ := y` and basis `1, x`. -/

/-- The polynomial `f₁ := y` of degree one over `ℤ/4`. -/
noncomputable abbrev f₁ : Polynomial (ZMod (2 ^ 2)) := Polynomial.X

theorem f₁_degree : f₁.degree ≤ 1 := by
  unfold f₁
  compute_degree!

theorem f₁_coeff : f₁.coeff 1 = 1 := by
  simp [f₁, Polynomial.coeff_X]

/-- The Eisenstein polynomial `g₁ := x^2 + 2` over `(ℤ/4)[y]/(y)`. -/
noncomputable abbrev g₁ : Polynomial (AdjoinRoot f₁) := Polynomial.X ^ 2 + Polynomial.C 2

theorem g₁_degree : g₁.degree ≤ 2 := by
  unfold g₁
  compute_degree!

theorem g₁_coeff : g₁.coeff 2 = 1 := by
  simp [g₁, Polynomial.coeff_X_pow]

/-- The basis `1, x` of `(ℤ/4)[x]/(x^2 + 2)`. -/
noncomputable abbrev b₁ :=
  FiniteChainRings.basis 2 2 1 2 f₁ g₁ f₁_degree f₁_coeff g₁_degree g₁_coeff

/-- The class `x₁` of the variable. -/
noncomputable abbrev x₁ : FiniteChainRings 2 2 f₁ g₁ := AdjoinRoot.root g₁

theorem x₁_sq : x₁ ^ 2 = -2 := by
  have h := AdjoinRoot.eval₂_root g₁
  simp only [g₁, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h
  have e : (AdjoinRoot.of g₁) 2 = 2 := map_ofNat _ 2
  rw [e] at h
  linear_combination h

theorem b₁_zero : b₁ 0 = 1 := by
  have h := FiniteChainRings.basis_apply 2 2 1 2 f₁ g₁ f₁_degree f₁_coeff g₁_degree g₁_coeff 0 0
  simp only [monicQuotientBasis_apply, Fin.val_zero, pow_zero, one_smul] at h
  exact h

theorem b₁_one : b₁ 1 = x₁ := by
  have h := FiniteChainRings.basis_apply 2 2 1 2 f₁ g₁ f₁_degree f₁_coeff g₁_degree g₁_coeff 0 1
  simp only [monicQuotientBasis_apply, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    one_smul] at h
  exact h

theorem two_eq : (2 : FiniteChainRings 2 2 f₁ g₁) = (2 : ZMod (2 ^ 2)) • b₁ 0 := by
  rw [b₁_zero, Algebra.smul_def, mul_one, map_ofNat]

/-- The products of the basis elements `1, x`. -/
theorem basis_mul_basis :
    b₁ 0 * b₁ 0 = b₁ 0 ∧ b₁ 0 * b₁ 1 = b₁ 1 ∧ b₁ 1 * b₁ 0 = b₁ 1 ∧
      b₁ 1 * b₁ 1 = (-2 : ZMod (2 ^ 2)) • b₁ 0 := by
  refine ⟨by rw [b₁_zero, one_mul], by rw [b₁_zero, one_mul], by rw [b₁_zero, mul_one], ?_⟩
  rw [b₁_one, b₁_zero, Algebra.smul_def, mul_one, ← pow_two, x₁_sq, map_neg, map_ofNat]

/-- Squaring: `(a + bx)^2 = (a^2 - 2b^2) + 2ab x`. -/
example : finiteChainRingSquaring 2 2 1 2 f₁ g₁ f₁_degree f₁_coeff g₁_degree g₁_coeff =
    ![X 0 ^ 2 - 2 * X 1 ^ 2, 2 * X 0 * X 1] := by
  obtain ⟨h00, h01, h10, h11⟩ := basis_mul_basis
  funext k
  fin_cases k <;>
    simp [finiteChainRingSquaring, diagonalPolynomial, bilinearTensor, Fin.sum_univ_two, h00, h01,
      h10, h11, map_ofNat] <;> ring

/-- The norm: `N(a + bx) = a^2 + 2b^2`. -/
example : finiteChainRingNorm 2 2 1 2 f₁ g₁ f₁_degree f₁_coeff g₁_degree g₁_coeff =
    fun _ => X 0 ^ 2 + 2 * X 1 ^ 2 := by
  obtain ⟨h00, h01, h10, h11⟩ := basis_mul_basis
  funext k
  simp [finiteChainRingNorm, normPolynomial, mulMatrixPolynomial, structureTensor, bilinearTensor,
    Matrix.det_fin_two, Fin.sum_univ_two, h00, h01, h10, h11, map_ofNat]
  ring

/-- The traces of `1` and `x` are `2` and `0`. -/
example : finiteChainRingTrace 2 2 1 2 f₁ g₁ f₁_degree f₁_coeff g₁_degree g₁_coeff (b₁ 0) = ![2] ∧
    finiteChainRingTrace 2 2 1 2 f₁ g₁ f₁_degree f₁_coeff g₁_degree g₁_coeff (b₁ 1) = ![0] := by
  obtain ⟨h00, h01, h10, h11⟩ := basis_mul_basis
  constructor <;> funext o <;>
    simp [finiteChainRingTrace, traceForm_apply, Fin.sum_univ_two, h00, h01, h10, h11,
      one_add_one_eq_two]

/-- Addition: `(1 + 3x) + (2 + 2x) = 3 + x` in `(ℤ/4)[x]/(x^2 + 2)`. -/
example : ∀ k, MvPolynomial.eval (Fin.append ![1, 3] ![2, 2])
    (finiteChainRingAddition 2 2 1 2 f₁ g₁ f₁_degree f₁_coeff g₁_degree g₁_coeff k) = ![3, 1] k := by
  intro k
  simp only [finiteChainRingAddition, basisAddition, MvPolynomial.eval_add, MvPolynomial.eval_X,
    Fin.append_left, Fin.append_right]
  revert k
  decide

end Catalogue.Tests.FiniteChainRings
