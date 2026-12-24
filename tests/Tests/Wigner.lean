import OpenTanuki.RepresentationTheory.Wigner

/-! Checks of the Wigner D-matrices. For spin one half, the substitution `(x, y) ↦ (x, y) g` sends
`y` to `g₀₁ x + g₁₁ y` and `x` to `g₀₀ x + g₁₀ y`, so in the basis `y, x` its matrix has rows
`(g₁₁, g₁₀)` and `(g₀₁, g₀₀)`. The comparison with sympy's `wigner_d` is in
`validate_wigner.py` in the agent's scratch directory. In quaternion coordinates the complex matrix
of `a + bi + cj + dk` is `[[a + bi, -(c + di)], [c - di, a - bi]]`, and the quaternion `i` covers
the rotation `diag(1, -1, -1)`. -/

namespace OpenTanuki.Tests.Wigner

open OpenTanuki OpenTanuki.RepresentationTheory MvPolynomial
open scoped Quaternion

example (g : Matrix (Fin 2) (Fin 2) ℚ) :
    (wignerSU2 1).map (aeval fun ab : Fin 2 × Fin 2 => g ab.1 ab.2) =
      !![g 1 1, g 1 0; g 0 1, g 0 0] := by
  rw [aeval_wignerSU2]
  ext i j
  rw [MatrixRep.ofRepresentation_apply, SU2Rep.monomialBasis_repr, substRepresentation_apply_coe,
    SU2Rep.monomialBasis_apply, SU2Rep.monomialForm_eq]
  fin_cases i <;> fin_cases j <;>
    simp [linearSubst_X, Fin.sum_univ_two, SU2Rep.exponent, coeff_X, coeff_C_mul,
      Finsupp.single_eq_single_iff]

/-- The SO(3) Wigner D-matrix of degree two is multiplicative on rational rotations. -/
example (g h : Matrix.specialOrthogonalGroup (Fin 3) ℚ) :
    (SO3Rep.wignerSO3 2).map
        (aeval fun ab : Fin 3 × Fin 3 => ((g * h : Matrix.specialOrthogonalGroup (Fin 3) ℚ) :
          Matrix (Fin 3) (Fin 3) ℚ) ab.1 ab.2) =
      (SO3Rep.wignerSO3 2).map
          (aeval fun ab : Fin 3 × Fin 3 => (g : Matrix (Fin 3) (Fin 3) ℚ) ab.1 ab.2) *
        (SO3Rep.wignerSO3 2).map
          (aeval fun ab : Fin 3 × Fin 3 => (h : Matrix (Fin 3) (Fin 3) ℚ) ab.1 ab.2) :=
  SO3Rep.aeval_wignerSO3_mul 2 g h

/-- Spin one half in quaternion coordinates: with `g = [[a + bi, -(c + di)], [c - di, a - bi]]`,
the rows `(g₁₁, g₁₀)` and `(g₀₁, g₀₀)`. -/
example (q : ℍ[ℂ]) : (wignerSU2Quat Complex.I 1).map (aeval ![q.re, q.imI, q.imJ, q.imK]) =
    !![q.re - Complex.I * q.imI, q.imJ - Complex.I * q.imK;
      -(q.imJ + Complex.I * q.imK), q.re + Complex.I * q.imI] := by
  rw [aeval_wignerSU2Quat, aeval_wignerSU2]
  ext i j
  rw [MatrixRep.ofRepresentation_apply, SU2Rep.monomialBasis_repr, substRepresentation_apply_coe,
    SU2Rep.monomialBasis_apply, SU2Rep.monomialForm_eq]
  fin_cases i <;> fin_cases j <;>
    simp [linearSubst_X, Fin.sum_univ_two, SU2Rep.exponent, coeff_X, coeff_C_mul,
      Finsupp.single_eq_single_iff] <;> simp [quaternionComplexMatrix]

/-- The entries of the Wigner D-matrix of spin one in quaternion coordinates are quadratic. -/
example (a b : Fin 3) : (wignerSU2Quat Complex.I 2 a b).IsHomogeneous 2 :=
  isHomogeneous_wignerSU2Quat Complex.I 2 a b

/-- The quaternion `i` covers the rotation by `π` about the `x`-axis. -/
example : AlgebraicGroups.Spin3.rotation (⟨0, 1, 0, 0⟩ : ℍ[ℚ]) = !![1, 0, 0; 0, -1, 0; 0, 0, -1] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [AlgebraicGroups.Spin3.rotation, Catalogue.quaternionRotationMatrix, vecOfMatrix]

/-- The Wigner D-matrix of SO(3) for degree two in quaternion coordinates is multiplicative on
unit quaternions, and its entries are quartic. -/
example (q r : ℍ[ℚ]) (hq : q * star q = 1) (hr : r * star r = 1) :
    (wignerSO3Quat 2).map (aeval ![(q * r).re, (q * r).imI, (q * r).imJ, (q * r).imK]) =
      (wignerSO3Quat 2).map (aeval ![q.re, q.imI, q.imJ, q.imK]) *
        (wignerSO3Quat 2).map (aeval ![r.re, r.imI, r.imJ, r.imK]) :=
  aeval_wignerSO3Quat_mul 2 hq hr

example (a b : Fin 5) : (wignerSO3Quat 2 a b).IsHomogeneous 4 :=
  isHomogeneous_wignerSO3Quat 2 a b

/-- Spin one half does not factor through the covering of SO(3). -/
example : ¬ ∃ σ : Matrix (Fin 3) (Fin 3) ℂ → Module.End ℂ (SU2Rep ℂ 1), ∀ q : ℍ[ℂ],
    q * star q = 1 → substRepresentation 1 (quaternionComplexMatrix Complex.I q) =
      σ (AlgebraicGroups.Spin3.rotation q) :=
  not_exists_factor_rotation Complex.I odd_one

end OpenTanuki.Tests.Wigner
