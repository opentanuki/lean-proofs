import Catalogue.Maps.Su2WignerDMatrix
import Catalogue.Maps.So3WignerDMatrix

/-! Checks of the definitions of the records M003408 and M003409 against values computed
independently in Python with sympy, by substituting the complex matrix of a quaternion into binary
forms and the rotation matrix of the quaternion `i` into the solid harmonics `y, z, x`
(`compute_reps.py` in the scratch directory of the representations share). -/

namespace Catalogue.Tests.WignerDMatrices

open Catalogue OpenTanuki OpenTanuki.RepresentationTheory MvPolynomial
open scoped Quaternion

/-! The map M003408: the Wigner D-matrix of SU(2). -/

/-- For spin one half, in the basis `y, x`, the Wigner D-matrix of `q = a + bi + cj + dk` is
`[[a - ib, c - id], [-(c + id), a + ib]]`, flattened row by row. -/
example (q : ℍ[ℂ]) (t : Fin 4) :
    aeval ![q.re, q.imI, q.imJ, q.imK] (su2WignerDMatrix ℂ Complex.I 1 t) =
      vecOfMatrix !![q.re - Complex.I * q.imI, q.imJ - Complex.I * q.imK;
        -(q.imJ + Complex.I * q.imK), q.re + Complex.I * q.imI] t := by
  have h : (wignerSU2Quat Complex.I 1).map (aeval ![q.re, q.imI, q.imJ, q.imK]) =
      !![q.re - Complex.I * q.imI, q.imJ - Complex.I * q.imK;
        -(q.imJ + Complex.I * q.imK), q.re + Complex.I * q.imI] := by
    rw [aeval_wignerSU2Quat, aeval_wignerSU2]
    ext i j
    rw [MatrixRep.ofRepresentation_apply, SU2Rep.monomialBasis_repr, substRepresentation_apply_coe,
      SU2Rep.monomialBasis_apply, SU2Rep.monomialForm_eq]
    fin_cases i <;> fin_cases j <;>
      simp [linearSubst_X, Fin.sum_univ_two, SU2Rep.exponent, coeff_X, coeff_C_mul,
        Finsupp.single_eq_single_iff] <;> simp [quaternionComplexMatrix]
  have := congrFun (congrFun h ((finProdFinEquiv (m := 2) (n := 2)).symm t).1)
    ((finProdFinEquiv (m := 2) (n := 2)).symm t).2
  simpa [su2WignerDMatrix, vecOfMatrix] using this

/-! The map M003409: the Wigner D-matrix of SO(3). -/

/-- The quaternion `i` covers the rotation `diag(1, -1, -1)`, which sends the basis vector `y` of
`V₁` to `-y`: the first diagonal entry of the Wigner D-matrix of degree one at `i` is `-1`. -/
example : aeval ![(0 : ℚ), 1, 0, 0] (so3WignerDMatrix ℚ 1 0) = -1 := by
  have hq : (⟨0, 1, 0, 0⟩ : ℍ[ℚ]) * star ⟨0, 1, 0, 0⟩ = 1 := by
    ext <;> simp
  have hrot : AlgebraicGroups.Spin3.rotation (⟨0, 1, 0, 0⟩ : ℍ[ℚ]) =
      !![1, 0, 0; 0, -1, 0; 0, 0, -1] := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [AlgebraicGroups.Spin3.rotation, Catalogue.quaternionRotationMatrix, vecOfMatrix]
  have hY : solidHarmonic (K := ℚ) 1 0 = X 1 := by
    simp [solidHarmonic, sinHarmonic, sinPoly_succ, cosPoly_zero, sinPoly_zero, zonalPoly_zero]
  have h := congrFun (congrFun (aeval_wignerSO3Quat_eq 1 hq) 0) 0
  rw [MatrixRep.ofRepresentation_apply] at h
  have hb : representation ℚ 1
      ⟨AlgebraicGroups.Spin3.rotation ⟨0, 1, 0, 0⟩, rotation_mem_specialOrthogonalGroup hq⟩
      (SO3Rep.basis ℚ 1 0) = -SO3Rep.basis ℚ 1 0 := by
    apply Subtype.ext
    simp [representation_apply_coe, SO3Rep.basis_apply, hrot, hY, linearSubst_X,
      Fin.sum_univ_three]
  rw [hb] at h
  show aeval ![(0 : ℚ), 1, 0, 0] (MvPolynomial.map (algebraMap ℚ ℚ) (wignerSO3Quat 1 0 0)) = -1
  simpa using h

end Catalogue.Tests.WignerDMatrices
