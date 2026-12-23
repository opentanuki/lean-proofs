import Catalogue.DualQuaternions

/-! Checks of the dual quaternion definitions against the records O000312, M001057, M001058,
M001059, M001060, M001061, M001062, M001063, and M001064. An element `p + εq` is written `dq p q`
from the coordinates of the quaternions `p, q`, with each dual-number coordinate `a + bε` written
`dx a b`; the checks are the order `1, i, j, k, ε, εi, εj, εk` of the basis, the record's product
`(p + εq)(p' + εq') = pp' + ε(pq' + qp')` and squaring formula, the three conjugations,
`σσ̄ = N(σ)`, `σσ⁻¹ = 1` for the generic dual quaternion, the identity
`σ(1 + εx)σ^♯ = pp̄ + ε(p x p̄ + q p̄ - p q̄)`, and the transformation of points at sample points
computed outside Lean, among them a rotation-free motion `x ↦ x + t` with `p = 1` and `q = t/2`. -/

namespace Catalogue.Tests.DualQuaternions

open Catalogue OpenTanuki MvPolynomial Module Quaternion

variable {R : Type*} [CommRing R]

theorem root_sq : AdjoinRoot.root (Polynomial.X ^ 2 : Polynomial R) ^ 2 = 0 := by
  have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 : Polynomial R)
  simpa only [Polynomial.eval₂_X_pow] using h

/-- The dual number `a + bε`. -/
noncomputable def dx (a b : R) : DualNumbers R :=
  AdjoinRoot.of _ a + AdjoinRoot.root _ * AdjoinRoot.of _ b

theorem dx_add (a b c d : R) : dx a b + dx c d = dx (a + c) (b + d) := by
  simp only [dx, map_add]; ring

theorem dx_sub (a b c d : R) : dx a b - dx c d = dx (a - c) (b - d) := by
  simp only [dx, map_sub]; ring

theorem dx_neg (a b : R) : -dx a b = dx (-a) (-b) := by
  simp only [dx, map_neg]; ring

theorem dx_mul (a b c d : R) : dx a b * dx c d = dx (a * c) (a * d + b * c) := by
  simp only [dx, map_add, map_mul]
  linear_combination (AdjoinRoot.of _ b * AdjoinRoot.of _ d) * (root_sq (R := R))

theorem dx_zero : dx (0 : R) 0 = 0 := by simp [dx]

theorem dx_one : dx (1 : R) 0 = 1 := by simp [dx]

/-- The dual quaternion `p + εq` from the coordinates of the quaternions `p` and `q`. -/
noncomputable def dq (p q : ℍ[R]) : DualQuaternions R :=
  ⟨dx p.re q.re, dx p.imI q.imI, dx p.imJ q.imJ, dx p.imK q.imK⟩

/-! The basis is `1, i, j, k` followed by `ε, εi, εj, εk`. -/

example (t : Fin 4) :
    DualQuaternions.basis R (finProdFinEquiv ((0 : Fin 2), t)) = dq (Quaternions.basis R t) 0 := by
  rw [DualQuaternions.basis_apply]
  fin_cases t <;> ext <;>
    simp [dq, dx, DualNumbers.basis, monicQuotientBasis_apply, Quaternions.basis,
      QuaternionAlgebra.basisOneIJK]

example (t : Fin 4) :
    DualQuaternions.basis R (finProdFinEquiv ((1 : Fin 2), t)) = dq 0 (Quaternions.basis R t) := by
  rw [DualQuaternions.basis_apply]
  fin_cases t <;> ext <;>
    simp [dq, dx, DualNumbers.basis, monicQuotientBasis_apply, Quaternions.basis,
      QuaternionAlgebra.basisOneIJK]

/-- The coordinates of `dx a b` in the basis `1, ε`. -/
theorem repr_dx (a b : R) (s : Fin 2) : (DualNumbers.basis R).repr (dx a b) s = ![a, b] s := by
  have h : dx a b = a • DualNumbers.basis R 0 + b • DualNumbers.basis R 1 := by
    simp [dx, DualNumbers.basis, monicQuotientBasis_apply, Algebra.smul_def, mul_comm]
  rw [h]
  fin_cases s <;> simp

/-- The coordinates of `p + εq` in the basis `1, i, j, k, ε, εi, εj, εk`. -/
def coords (p q : ℍ[R]) : Fin 8 → R :=
  ![p.re, p.imI, p.imJ, p.imK, q.re, q.imI, q.imJ, q.imK]

theorem repr_dq (p q : ℍ[R]) : ⇑((DualQuaternions.basis R).repr (dq p q)) = coords p q := by
  funext k
  obtain ⟨⟨s, t⟩, rfl⟩ := (finProdFinEquiv : Fin 2 × Fin 4 ≃ Fin (2 * 4)).surjective k
  rw [DualQuaternions.basis, Basis.repr_reindex_apply, Equiv.symm_apply_apply,
    Basis.smulTower_repr_mk, Quaternions.basis, QuaternionAlgebra.coe_basisOneIJK_repr]
  fin_cases s <;> fin_cases t <;> simp [dq, repr_dx, coords] <;> rfl

/-- The product of dual quaternions in terms of quaternions. -/
theorem dq_mul (p q p' q' : ℍ[R]) : dq p q * dq p' q' = dq (p * p') (p * q' + q * p') := by
  ext <;>
    simp only [dq, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
      QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
      QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add, dx_mul, dx_add, dx_sub, dx_neg,
      ← dx_one, ← dx_zero] <;>
    congr 1 <;> ring

/-! The product `(p + εq)(p' + εq') = pp' + ε(pq' + qp')`, and squaring `p^2 + ε(pq + qp)`. -/

example (p q p' q' : ℍ[R]) :
    dualQuaternionMultiplication R (dq p q) (dq p' q') = dq (p * p') (p * q' + q * p') :=
  dq_mul p q p' q'

example (p q : ℍ[R]) : (fun k => eval (coords p q) (dualQuaternionSquaring R k)) =
    coords (p * p) (p * q + q * p) := by
  funext k
  have h := eval_diagonalPolynomial (DualQuaternions.basis R) (DualQuaternions.basis R)
    (LinearMap.mul R (DualQuaternions R)) (dq p q) k
  rw [repr_dq, LinearMap.mul_apply', dq_mul, repr_dq] at h
  exact h

/-! The conjugations: `σ̄ = p̄ + εq̄`, `σ° = p - εq`, and `σ^♯ = p̄ - εq̄`. -/

theorem dualNumberConjugation_dx (a b : R) : dualNumberConjugation R (dx a b) = dx a (-b) := by
  have h : dx a b = a • DualNumbers.basis R 0 + b • DualNumbers.basis R 1 := by
    simp [dx, DualNumbers.basis, monicQuotientBasis_apply, Algebra.smul_def, mul_comm]
  have h' : dx a (-b) = a • DualNumbers.basis R 0 + (-b) • DualNumbers.basis R 1 := by
    simp [dx, DualNumbers.basis, monicQuotientBasis_apply, Algebra.smul_def, mul_comm]
  rw [h, h']
  simp [dualNumberConjugation, Hypercomplex.diagonalMap_basis]

example (p q : ℍ[R]) : dualQuaternionConjugation R (dq p q) =
    dq (quaternionConjugation R p) (quaternionConjugation R q) := by
  ext <;> simp [dualQuaternionConjugation, quaternionConjugation, dq, dx_neg]

example (p q : ℍ[R]) : dualQuaternionDualConjugation R (dq p q) = dq p (-q) := by
  ext <;> simp [dualQuaternionDualConjugation, Hypercomplex.quaternionMap, dq,
    dualNumberConjugation_dx]

/-- The combined conjugation of `p + εq` is `p̄ - εq̄`. -/
theorem combinedConjugation_dq (p q : ℍ[R]) : dualQuaternionCombinedConjugation R (dq p q) =
    dq (quaternionConjugation R p) (-quaternionConjugation R q) := by
  ext <;> simp [dualQuaternionCombinedConjugation, Hypercomplex.quaternionMap, quaternionConjugation,
    dq, dx_neg, dualNumberConjugation_dx]

/-! The norm: `σσ̄ = N(σ)`, with the coordinates of `N(σ)` in the basis `1, ε`. -/

example (p q : ℍ[R]) : dq p q * dualQuaternionConjugation R (dq p q) =
    ⟨dx (eval (coords p q) (dualQuaternionNorm R 0)) (eval (coords p q) (dualQuaternionNorm R 1)),
      0, 0, 0⟩ := by
  ext <;>
    simp only [dualQuaternionConjugation, LinearMap.restrictScalars_apply, quaternionConjugation,
      LinearMap.coe_mk, AddHom.coe_mk, dq, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, dx_mul, dx_add, dx_sub, dx_neg,
      ← dx_one, ← dx_zero] <;>
    simp [dualQuaternionNorm, coords] <;> congr 1 <;> ring

/-! The inverse: `σσ⁻¹ = 1` for the generic dual quaternion over the rational functions. -/

open StraightLine.Division (vars RatFun) in
example (F : Type*) [Field F] :
    dq ⟨vars 8 F 0, vars 8 F 1, vars 8 F 2, vars 8 F 3⟩ ⟨vars 8 F 4, vars 8 F 5, vars 8 F 6, vars 8 F 7⟩ *
      dq ⟨dualQuaternionInverse F 0, dualQuaternionInverse F 1, dualQuaternionInverse F 2,
          dualQuaternionInverse F 3⟩
        ⟨dualQuaternionInverse F 4, dualQuaternionInverse F 5, dualQuaternionInverse F 6,
          dualQuaternionInverse F 7⟩ = 1 := by
  set P : ℍ[RatFun 8 F] := ⟨vars 8 F 0, vars 8 F 1, vars 8 F 2, vars 8 F 3⟩ with hP
  set Q : ℍ[RatFun 8 F] := ⟨vars 8 F 4, vars 8 F 5, vars 8 F 6, vars 8 F 7⟩ with hQ
  have hn0 : vars 8 F 0 ^ 2 + vars 8 F 1 ^ 2 + vars 8 F 2 ^ 2 + vars 8 F 3 ^ 2 ≠ 0 := by
    intro h
    have h' : (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2 : MvPolynomial (Fin 8) F) = 0 := by
      apply IsFractionRing.injective (MvPolynomial (Fin 8) F) (RatFun 8 F)
      simpa [StraightLine.Division.vars] using h
    have := congrArg (eval ![1, 0, 0, 0, 0, 0, 0, 0]) h'
    simp at this
  set Pinv := (vars 8 F 0 ^ 2 + vars 8 F 1 ^ 2 + vars 8 F 2 ^ 2 + vars 8 F 3 ^ 2)⁻¹ •
    quaternionConjugation _ P with hPinv
  have hPP : P * Pinv = 1 := by
    ext <;> simp [hP, hPinv, quaternionConjugation] <;> field_simp <;> ring
  have hinv : (⟨dualQuaternionInverse F 0, dualQuaternionInverse F 1, dualQuaternionInverse F 2,
      dualQuaternionInverse F 3⟩ : ℍ[RatFun 8 F]) = Pinv := by
    ext <;> rfl
  have hd : (⟨dualQuaternionInverse F 4, dualQuaternionInverse F 5, dualQuaternionInverse F 6,
      dualQuaternionInverse F 7⟩ : ℍ[RatFun 8 F]) = -(Pinv * Q * Pinv) := by
    ext <;> rfl
  rw [hinv, hd, dq_mul, hPP, mul_neg, ← mul_assoc, ← mul_assoc, hPP, one_mul, neg_add_cancel]
  ext <;> simp [dq, dx]

/-! The transformation of points comes from `σ(1 + εx)σ^♯ = pp̄ + ε(p x p̄ + q p̄ - p q̄)`. -/

example (p q x : ℍ[R]) :
    dq p q * dq 1 x * dualQuaternionCombinedConjugation R (dq p q) =
      dq (p * quaternionConjugation R p) (p * x * quaternionConjugation R p +
        q * quaternionConjugation R p - p * quaternionConjugation R q) := by
  rw [combinedConjugation_dq, dq_mul, dq_mul]
  congr 1
  · rw [mul_one]
  · simp only [mul_one, mul_neg, add_mul]
    abel

/-! The transformation of points: `w = p x p̄ + q p̄ - p q̄` at a sample point, a motion `x ↦ x + t`
for `p = 1` and `q = t/2` with `t = (2, 4, 6)`, and the real part of `p x p̄ + q p̄ - p q̄` is `0`. -/

example : (fun k => eval ![1, 2, 0, 1, 0, 1, -1, 2, 3, -1, 2]
    (dualQuaternionPointTransformation ℤ k)) = ![26, -6, 4] := by
  funext k
  fin_cases k <;>
    simp [dualQuaternionPointTransformation, quaternionConjugation, Quaternions.imPart]

example : (fun k => eval ![1, 0, 0, 0, 0, 1, 2, 3, 3, -1, 2]
    (dualQuaternionPointTransformation ℤ k)) = ![5, 3, 8] := by
  funext k
  fin_cases k <;>
    simp [dualQuaternionPointTransformation, quaternionConjugation, Quaternions.imPart]

example (p q : ℍ[R]) (x : Fin 3 → R) :
    (p * ⟨0, x 0, x 1, x 2⟩ * quaternionConjugation R p + q * quaternionConjugation R p -
      p * quaternionConjugation R q).re = 0 := by
  simp [quaternionConjugation]
  ring

end Catalogue.Tests.DualQuaternions
