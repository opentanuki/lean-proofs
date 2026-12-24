import Catalogue.HurwitzQuaternions
import Catalogue.CayleyIntegralOctonions
import Catalogue.LipschitzQuaternions

/-! Checks of the definitions of the records O000966 (Lipschitz quaternions), O000967 (Hurwitz
quaternions), M003112-M003116 (their multiplication, squaring, conjugation, norm, and trace), M003124 (Hurwitz quaternion
addition),
O000968 (Cayley integral octonions), and M003117-M003122 (their multiplication, squaring,
conjugation, norm, trace, and associator), and M003125 (Octavian addition). The expected values were computed outside Lean, with the
quaternion product and the Cayley-Dickson product `(a, b)(c, d) := (ac - d̄b, da + bc̄)` over the
rationals, from the integral bases of the records: `h = (1 + i + j + k)/2` gives `h^2 = h - 1`,
`ij = k = 2h - 1 - i - j`, `h̄ = 1 - h`, `N(h) = 1`, `N(1 + i) = 2`, and `Tr(h) = 1`; the octavian
basis gives `b_1 b_2 = e_3 = 2b_3 - b_0 - b_1 - b_2`, `b̄_3 = b_0 - b_3`, `N(b_0 + b_3) = 3`,
`Tr(b_3) = 1`, and the associator `(b_1 b_2) b_4 - b_1 (b_2 b_4) = 2e_7 = -2b_0 - 2b_2 - 2b_4 + 4b_7`. -/

namespace Catalogue.Tests.IntegralOrders

open Catalogue OpenTanuki MvPolynomial Module

/-! Lipschitz quaternions: `ij = k` and `ji = -k`. -/

example : LipschitzQuaternions.basis 1 * LipschitzQuaternions.basis 2 = LipschitzQuaternions.basis 3 := by
  ext <;> simp [LipschitzQuaternions.basis, Quaternions.basis, QuaternionAlgebra.basisOneIJK]

example : LipschitzQuaternions.basis 2 * LipschitzQuaternions.basis 1 = -LipschitzQuaternions.basis 3 := by
  ext <;> simp [LipschitzQuaternions.basis, Quaternions.basis, QuaternionAlgebra.basisOneIJK]

/-! Hurwitz quaternions, in the basis `1, i, j, h`, checked coordinate by coordinate. -/

theorem hurwitz_basis (i : Fin 4) :
    HurwitzQuaternions.basis i = StructAlg.equivFun.symm (Pi.single i 1) := by
  funext k
  refine (StructAlg.basis_apply (R := ℤ) (T := HurwitzQuaternions.tensor) i k).trans ?_
  rw [StructAlg.equivFun_symm_apply, Pi.single_apply]
  by_cases h : i = k
  · subst h
    simp
  · simp [h, Ne.symm h]

theorem hurwitz_repr (x : HurwitzQuaternions) (k : Fin 4) : HurwitzQuaternions.basis.repr x k = x k :=
  rfl

theorem hurwitz_conjugation_apply (x : HurwitzQuaternions) (k : Fin 4) :
    hurwitzQuaternionConjugation x k = ∑ i, HurwitzQuaternions.conjugationMatrix k i * x i := by
  change (Matrix.mulVec HurwitzQuaternions.conjugationMatrix (x : Fin 4 → ℤ)) k = _
  simp [Matrix.mulVec, dotProduct]

/-- `h^2 = h - 1`. -/
example : ∀ k, hurwitzQuaternionMultiplication (HurwitzQuaternions.basis 3)
    (HurwitzQuaternions.basis 3) k = ![-1, 0, 0, 1] k := by
  rw [hurwitzQuaternionMultiplication, LinearMap.mul_apply', hurwitz_basis]
  decide +kernel

/-- `ij = 2h - 1 - i - j`, which is `k`. -/
example : ∀ k, hurwitzQuaternionMultiplication (HurwitzQuaternions.basis 1)
    (HurwitzQuaternions.basis 2) k = ![-1, -1, -1, 2] k := by
  rw [hurwitzQuaternionMultiplication, LinearMap.mul_apply', hurwitz_basis, hurwitz_basis]
  decide +kernel

/-- The conjugate of `h` is `1 - h`. -/
example : ∀ k, hurwitzQuaternionConjugation (HurwitzQuaternions.basis 3) k = ![1, 0, 0, -1] k := by
  intro k
  rw [hurwitz_conjugation_apply, hurwitz_basis]
  revert k
  decide +kernel

/-- The sum of `h` and `i` has coordinates `(0, 1, 0, 1)`. -/
example : ∀ k, MvPolynomial.eval (Fin.append ![0, 0, 0, 1] ![0, 1, 0, 0]) (hurwitzQuaternionAddition k) =
    ![0, 1, 0, 1] k := by
  intro k
  simp only [hurwitzQuaternionAddition, basisAddition, MvPolynomial.eval_add, MvPolynomial.eval_X,
    Fin.append_left, Fin.append_right]
  revert k
  decide +kernel

/-- The norm of `h` is `1` and the norm of `1 + i` is `2`. -/
example : eval ![0, 0, 0, 1] (hurwitzQuaternionNorm 0) = 1 ∧
    eval ![1, 1, 0, 0] (hurwitzQuaternionNorm 0) = 2 := by
  simp [hurwitzQuaternionNorm]

/-- The trace of `h` is `1`. -/
example : hurwitzQuaternionTrace (HurwitzQuaternions.basis 3) 0 = 1 := by
  rw [hurwitz_basis]
  change (Matrix.mulVec (Matrix.of ![![(2 : ℤ), 0, 0, 1]]) (Pi.single 3 1 : Fin 4 → ℤ)) 0 = 1
  decide +kernel

/-- Squaring at the coordinates of `h` gives the coordinates of `h - 1`. -/
example : ∀ k, eval (HurwitzQuaternions.basis.repr (HurwitzQuaternions.basis 3))
    (hurwitzQuaternionSquaring k) = ![-1, 0, 0, 1] k := by
  intro k
  rw [hurwitzQuaternionSquaring, eval_diagonalPolynomial, LinearMap.mul_apply', hurwitz_repr, hurwitz_basis]
  revert k
  decide +kernel

/-! Cayley integral octonions, in the basis `b_0, …, b_7`, checked coordinate by coordinate. -/

theorem octavian_basis (i : Fin 8) :
    CayleyIntegralOctonions.basis i = StructAlg.equivFun.symm (Pi.single i 1) := by
  funext k
  refine (StructAlg.basis_apply (R := ℤ) (T := CayleyIntegralOctonions.tensor) i k).trans ?_
  rw [StructAlg.equivFun_symm_apply, Pi.single_apply]
  by_cases h : i = k
  · subst h
    simp
  · simp [h, Ne.symm h]

theorem octavian_repr (x : CayleyIntegralOctonions) (k : Fin 8) : CayleyIntegralOctonions.basis.repr x k = x k :=
  rfl

theorem octavian_conjugation_apply (x : CayleyIntegralOctonions) (k : Fin 8) :
    octavianConjugation x k = ∑ i, CayleyIntegralOctonions.conjugationMatrix k i * x i := by
  change (Matrix.mulVec CayleyIntegralOctonions.conjugationMatrix (x : Fin 8 → ℤ)) k = _
  simp [Matrix.mulVec, dotProduct]

theorem octavian_sub_apply (x y : CayleyIntegralOctonions) (k : Fin 8) : (x - y) k = x k - y k :=
  rfl

/-- `b_1 b_2 = 2b_3 - b_0 - b_1 - b_2`, which is `e_3`. -/
example : ∀ k, octavianMultiplication (CayleyIntegralOctonions.basis 1)
    (CayleyIntegralOctonions.basis 2) k = ![-1, -1, -1, 2, 0, 0, 0, 0] k := by
  rw [octavianMultiplication, LinearMap.mul_apply', octavian_basis, octavian_basis]
  decide +kernel

/-- The associator `(b_1 b_2) b_4 - b_1 (b_2 b_4) = -2b_0 - 2b_2 - 2b_4 + 4b_7`. -/
example : ∀ k, octavianAssociator (CayleyIntegralOctonions.basis 1) (CayleyIntegralOctonions.basis 2)
    (CayleyIntegralOctonions.basis 4) k = ![-2, 0, -2, 0, -2, 0, 0, 4] k := by
  intro k
  rw [octavianAssociator, associatorMap_apply, octavian_sub_apply, StructAlg.mul_apply,
    StructAlg.mul_apply, octavian_basis, octavian_basis, octavian_basis]
  revert k
  decide +kernel

/-- The conjugate of `b_3` is `b_0 - b_3`. -/
example : ∀ k, octavianConjugation (CayleyIntegralOctonions.basis 3) k = ![1, 0, 0, -1, 0, 0, 0, 0] k := by
  intro k
  rw [octavian_conjugation_apply, octavian_basis]
  revert k
  decide +kernel

/-- The sum of `b_0 + b_3` and `b_3 - b_7` has coordinates `(1, 0, 0, 2, 0, 0, 0, -1)`. -/
example : ∀ k, MvPolynomial.eval (Fin.append ![1, 0, 0, 1, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 0, 0, -1])
    (octavianAddition k) = ![1, 0, 0, 2, 0, 0, 0, -1] k := by
  intro k
  simp only [octavianAddition, basisAddition, MvPolynomial.eval_add, MvPolynomial.eval_X,
    Fin.append_left, Fin.append_right]
  revert k
  decide +kernel

/-- The norm of `b_0 + b_3` is `3`, and the norm of `b_5` is `1`. -/
example : eval ![1, 0, 0, 1, 0, 0, 0, 0] (octavianNorm 0) = 3 ∧
    eval ![0, 0, 0, 0, 0, 1, 0, 0] (octavianNorm 0) = 1 := by
  simp [octavianNorm, Fin.sum_univ_eight]

/-- The trace of `b_3` is `1`. -/
example : octavianTrace (CayleyIntegralOctonions.basis 3) 0 = 1 := by
  rw [octavian_basis]
  change (Matrix.mulVec (Matrix.of ![![(2 : ℤ), 0, 0, 1, 0, 1, 0, 1]]) (Pi.single 3 1 : Fin 8 → ℤ)) 0 = 1
  decide +kernel

/-- Squaring at the coordinates of `b_3` gives the coordinates of `b_3 - b_0`. -/
example : ∀ k, eval (CayleyIntegralOctonions.basis.repr (CayleyIntegralOctonions.basis 3))
    (octavianSquaring k) = ![-1, 0, 0, 1, 0, 0, 0, 0] k := by
  intro k
  rw [octavianSquaring, eval_diagonalPolynomial, LinearMap.mul_apply', octavian_repr, octavian_basis]
  revert k
  decide +kernel

end Catalogue.Tests.IntegralOrders
