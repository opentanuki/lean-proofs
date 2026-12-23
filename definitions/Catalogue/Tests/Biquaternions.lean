import Catalogue.Biquaternions

/-! Checks of the biquaternion definitions against the records O000311, M001050, M001051,
M001052, M001053, M001054, M001055, and M001056. An element `q_r + h q_i` is written `bq q_r q_i`
from the coordinates of the quaternions `q_r, q_i`, with each complex coordinate `a + bh` written
`cx a b`; the checks are the order `1, i, j, k, h, hi, hj, hk` of the basis, the record's product
`(p_r + h p_i)(q_r + h q_i) = (p_r q_r - p_i q_i) + h (p_r q_i + p_i q_r)` and squaring formula,
the three conjugations, `q q̄ = N(q)`, and `q q⁻¹ = 1` for the generic biquaternion. -/

namespace Catalogue.Tests.Biquaternions

open Catalogue OpenTanuki MvPolynomial Module Quaternion

variable {R : Type*} [CommRing R]

theorem root_sq : AdjoinRoot.root (Polynomial.X ^ 2 + 1 : Polynomial R) ^ 2 = -1 := by
  have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 + 1 : Polynomial R)
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_one] at h
  linear_combination h

/-- The complex number `a + bh`. -/
noncomputable def cx (a b : R) : ComplexNumbers R :=
  AdjoinRoot.of _ a + AdjoinRoot.root _ * AdjoinRoot.of _ b

theorem cx_add (a b c d : R) : cx a b + cx c d = cx (a + c) (b + d) := by
  simp only [cx, map_add]; ring

theorem cx_sub (a b c d : R) : cx a b - cx c d = cx (a - c) (b - d) := by
  simp only [cx, map_sub]; ring

theorem cx_neg (a b : R) : -cx a b = cx (-a) (-b) := by
  simp only [cx, map_neg]; ring

theorem cx_mul (a b c d : R) : cx a b * cx c d = cx (a * c - b * d) (a * d + b * c) := by
  simp only [cx, map_sub, map_add, map_mul]
  linear_combination (AdjoinRoot.of _ b * AdjoinRoot.of _ d) * (root_sq (R := R))

theorem cx_zero : cx (0 : R) 0 = 0 := by simp [cx]

theorem cx_one : cx (1 : R) 0 = 1 := by simp [cx]

/-- The biquaternion `p + h q` from the coordinates of the quaternions `p` and `q`. -/
noncomputable def bq (p q : ℍ[R]) : Biquaternions R :=
  ⟨cx p.re q.re, cx p.imI q.imI, cx p.imJ q.imJ, cx p.imK q.imK⟩

/-! The basis is `1, i, j, k` followed by `h, hi, hj, hk`. -/

example (t : Fin 4) :
    Biquaternions.basis R (finProdFinEquiv ((0 : Fin 2), t)) = bq (Quaternions.basis R t) 0 := by
  rw [Biquaternions.basis_apply]
  fin_cases t <;> ext <;>
    simp [bq, cx, ComplexNumbers.basis, monicQuotientBasis_apply, Quaternions.basis,
      QuaternionAlgebra.basisOneIJK]

example (t : Fin 4) :
    Biquaternions.basis R (finProdFinEquiv ((1 : Fin 2), t)) = bq 0 (Quaternions.basis R t) := by
  rw [Biquaternions.basis_apply]
  fin_cases t <;> ext <;>
    simp [bq, cx, ComplexNumbers.basis, monicQuotientBasis_apply, Quaternions.basis,
      QuaternionAlgebra.basisOneIJK]

/-! The product `(p_r + h p_i)(q_r + h q_i) = (p_r q_r - p_i q_i) + h (p_r q_i + p_i q_r)`. -/

example (pr pi qr qi : ℍ[R]) : biquaternionMultiplication R (bq pr pi) (bq qr qi) =
    bq (pr * qr - pi * qi) (pr * qi + pi * qr) := by
  ext <;>
    simp only [biquaternionMultiplication, LinearMap.mul_apply', bq, QuaternionAlgebra.re_mul,
      QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul,
      QuaternionAlgebra.re_sub, QuaternionAlgebra.imI_sub, QuaternionAlgebra.imJ_sub,
      QuaternionAlgebra.imK_sub, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
      QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add, cx_mul, cx_add, cx_sub, cx_neg,
      ← cx_one, ← cx_zero] <;>
    congr 1 <;> ring

/-- The coordinates of `cx a b` in the basis `1, h`. -/
theorem repr_cx (a b : R) (s : Fin 2) : (ComplexNumbers.basis R).repr (cx a b) s = ![a, b] s := by
  have h : cx a b = a • ComplexNumbers.basis R 0 + b • ComplexNumbers.basis R 1 := by
    simp [cx, ComplexNumbers.basis, monicQuotientBasis_apply, Algebra.smul_def, mul_comm]
  rw [h]
  fin_cases s <;> simp

/-- The coordinates of `p + hq` in the basis `1, i, j, k, h, hi, hj, hk`. -/
def coords (p q : ℍ[R]) : Fin 8 → R :=
  ![p.re, p.imI, p.imJ, p.imK, q.re, q.imI, q.imJ, q.imK]

theorem repr_bq (p q : ℍ[R]) : ⇑((Biquaternions.basis R).repr (bq p q)) = coords p q := by
  funext k
  obtain ⟨⟨s, t⟩, rfl⟩ := (finProdFinEquiv : Fin 2 × Fin 4 ≃ Fin (2 * 4)).surjective k
  rw [Biquaternions.basis, Basis.repr_reindex_apply, Equiv.symm_apply_apply,
    Basis.smulTower_repr_mk, Quaternions.basis, QuaternionAlgebra.coe_basisOneIJK_repr]
  fin_cases s <;> fin_cases t <;> simp [bq, repr_cx, coords] <;> rfl

/-! Squaring is `(p^2 - q^2) + h (pq + qp)`. -/

example (p q : ℍ[R]) : (fun k => eval (coords p q) (biquaternionSquaring R k)) =
    coords (p * p - q * q) (p * q + q * p) := by
  funext k
  have h := eval_diagonalPolynomial (Biquaternions.basis R) (Biquaternions.basis R)
    (LinearMap.mul R (Biquaternions R)) (bq p q) k
  rw [repr_bq, LinearMap.mul_apply'] at h
  have hm : bq p q * bq p q = bq (p * p - q * q) (p * q + q * p) := by
    ext <;>
      simp only [bq, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
        QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_sub,
        QuaternionAlgebra.imI_sub, QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub,
        QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add,
        QuaternionAlgebra.imK_add, cx_mul, cx_add, cx_sub, cx_neg, ← cx_one, ← cx_zero] <;>
      congr 1 <;> ring
  rw [hm, repr_bq] at h
  exact h

/-! The conjugations: `q̄ = q̄_r + h q̄_i`, `q^⋆ = q_r - h q_i`, and `q̄^⋆ = q̄_r - h q̄_i`. -/

theorem complexConjugation_cx (a b : R) : complexConjugation R (cx a b) = cx a (-b) := by
  have h : cx a b = a • ComplexNumbers.basis R 0 + b • ComplexNumbers.basis R 1 := by
    simp [cx, ComplexNumbers.basis, monicQuotientBasis_apply, Algebra.smul_def, mul_comm]
  have h' : cx a (-b) = a • ComplexNumbers.basis R 0 + (-b) • ComplexNumbers.basis R 1 := by
    simp [cx, ComplexNumbers.basis, monicQuotientBasis_apply, Algebra.smul_def, mul_comm]
  rw [h, h']
  simp [complexConjugation]

example (p q : ℍ[R]) :
    biquaternionConjugation R (bq p q) = bq (quaternionConjugation R p) (quaternionConjugation R q) := by
  ext <;> simp [biquaternionConjugation, quaternionConjugation, bq, cx_neg]

example (p q : ℍ[R]) : biquaternionComplexConjugation R (bq p q) = bq p (-q) := by
  ext <;> simp [biquaternionComplexConjugation, Hypercomplex.quaternionMap, bq, complexConjugation_cx]

example (p q : ℍ[R]) :
    biquaternionTotalConjugation R (bq p q) =
      bq (quaternionConjugation R p) (-quaternionConjugation R q) := by
  ext <;> simp [biquaternionTotalConjugation, Hypercomplex.quaternionMap, quaternionConjugation, bq,
    cx_neg, complexConjugation_cx]

/-! The norm: `q q̄ = N(q)`, with the coordinates of `N(q)` in the basis `1, h`. -/

example (p q : ℍ[R]) : bq p q * biquaternionConjugation R (bq p q) =
    ⟨cx (eval (coords p q) (biquaternionNorm R 0)) (eval (coords p q) (biquaternionNorm R 1)),
      0, 0, 0⟩ := by
  ext <;>
    simp only [biquaternionConjugation, LinearMap.restrictScalars_apply, quaternionConjugation,
      LinearMap.coe_mk, AddHom.coe_mk, bq, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, cx_mul, cx_add, cx_sub, cx_neg,
      ← cx_one, ← cx_zero] <;>
    simp [biquaternionNorm, coords] <;> congr 1 <;> ring

/-! The inverse: `q q⁻¹ = 1` for the generic biquaternion over the rational functions. -/

open StraightLine.Division (vars RatFun) in
example (F : Type*) [Field F] :
    bq ⟨vars 8 F 0, vars 8 F 1, vars 8 F 2, vars 8 F 3⟩ ⟨vars 8 F 4, vars 8 F 5, vars 8 F 6, vars 8 F 7⟩ *
      bq ⟨biquaternionInverse F 0, biquaternionInverse F 1, biquaternionInverse F 2,
          biquaternionInverse F 3⟩
        ⟨biquaternionInverse F 4, biquaternionInverse F 5, biquaternionInverse F 6,
          biquaternionInverse F 7⟩ = 1 := by
  set u := vars 8 F 0 ^ 2 + vars 8 F 1 ^ 2 + vars 8 F 2 ^ 2 + vars 8 F 3 ^ 2 -
    (vars 8 F 4 ^ 2 + vars 8 F 5 ^ 2 + vars 8 F 6 ^ 2 + vars 8 F 7 ^ 2) with hu
  set v := 2 * (vars 8 F 0 * vars 8 F 4 + vars 8 F 1 * vars 8 F 5 + vars 8 F 2 * vars 8 F 6 +
    vars 8 F 3 * vars 8 F 7) with hv
  have hD : u ^ 2 + v ^ 2 ≠ 0 := by
    intro h
    have h' : ((X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2 - (X 4 ^ 2 + X 5 ^ 2 + X 6 ^ 2 + X 7 ^ 2)) ^ 2 +
        (2 * (X 0 * X 4 + X 1 * X 5 + X 2 * X 6 + X 3 * X 7)) ^ 2 : MvPolynomial (Fin 8) F) = 0 := by
      apply IsFractionRing.injective (MvPolynomial (Fin 8) F) (RatFun 8 F)
      simpa [StraightLine.Division.vars, hu, hv, map_ofNat] using h
    have := congrArg (eval ![1, 0, 0, 0, 0, 0, 0, 0]) h'
    simp at this
  ext <;>
    simp only [bq, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
      QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_one, QuaternionAlgebra.imI_one,
      QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one, cx_mul, cx_add, cx_sub, cx_neg,
      ← cx_one, ← cx_zero] <;>
    congr 1 <;> simp [biquaternionInverse, ← hu, ← hv] <;> field_simp <;> ring

end Catalogue.Tests.Biquaternions
