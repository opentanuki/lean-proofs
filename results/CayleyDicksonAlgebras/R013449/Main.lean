import Catalogue.Quaternions
import Catalogue.CayleyDicksonAlgebras
import Catalogue.Properties.Transfer
import Catalogue.RankHelpers.FiniteInstances
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Algebra.LocalRank
import OpenTanuki.Algebra.NaiveBounds
import OpenTanuki.Algebra.Wedderburn
import OpenTanuki.Standard.Strassen
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers the quaternions are isomorphic to the `2 × 2` matrices, by
`i ↦ [[√-1, 0], [0, -√-1]]` and `j ↦ [[0, 1], [-1, 0]]`. The matrix algebra is simple of dimension
four, so the Alder-Strassen bound gives tensor rank at least seven, and Strassen's algorithm gives
seven. The Cayley-Dickson algebra after two doublings has the structure constants of the
quaternions. -/

namespace CayleyDicksonAlgebras.R013449
open OpenTanuki Catalogue Module Quaternion

/-- The ring homomorphism `a + bi + cj + dk ↦ [[a + b√-1, c + d√-1], [-c + d√-1, a - b√-1]]` from
the complex quaternions to the `2 × 2` complex matrices. -/
noncomputable def toMatrix : ℍ[ℂ] →+* Matrix (Fin 2) (Fin 2) ℂ where
  toFun x := !![x.re + x.imI * Complex.I, x.imJ + x.imK * Complex.I;
    -x.imJ + x.imK * Complex.I, x.re - x.imI * Complex.I]
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The complex quaternions are isomorphic to the `2 × 2` complex matrices by `toMatrix`. -/
noncomputable def matrixEquiv : ℍ[ℂ] ≃+* Matrix (Fin 2) (Fin 2) ℂ :=
  { toMatrix with
    invFun M := ⟨(M 0 0 + M 1 1) / 2, -(M 0 0 - M 1 1) * Complex.I / 2, (M 0 1 - M 1 0) / 2,
      -(M 0 1 + M 1 0) * Complex.I / 2⟩
    left_inv x := by
      ext <;> simp [toMatrix] <;> ring_nf <;> simp [Complex.I_sq]
    right_inv M := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [toMatrix] <;> ring_nf <;> simp [Complex.I_sq] <;> ring }

/-- The isomorphism is linear over the complex numbers. -/
noncomputable def linearEquiv : ℍ[ℂ] ≃ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  { matrixEquiv with
    map_smul' c x := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [matrixEquiv, toMatrix] <;> ring }

/-- Isomorphic algebras have the same multiplication rank. -/
theorem algebraRank_quaternions_eq : algebraRank ℂ ℍ[ℂ] = algebraRank ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
  (bilinearRank_congr (LinearMap.mul ℂ ℍ[ℂ]) (LinearMap.mul ℂ (Matrix (Fin 2) (Fin 2) ℂ))
    linearEquiv linearEquiv linearEquiv fun x y => (map_mul matrixEquiv x y).symm).symm

/-- The complex quaternions are simple of dimension four, so the Alder-Strassen bound gives seven. -/
theorem le_algebraRank : 7 ≤ algebraRank ℂ ℍ[ℂ] := by
  have : IsSimpleRing ℍ[ℂ] := by
    have h := (Catalogue.Properties.isSimple_congr matrixEquiv).mpr (IsSimpleRing.matrix (Fin 2) ℂ)
    exact h
  have h := algebraRank_alderStrassen_simple ℂ ℍ[ℂ]
  rw [finrank_eq_of_basis (Quaternions.basis ℂ)] at h
  exact h

/-- Strassen's algorithm for the `2 × 2` matrices gives seven. -/
theorem algebraRank_le : algebraRank ℂ ℍ[ℂ] ≤ 7 := by
  rw [algebraRank_quaternions_eq, algebraRank_matrix_eq]
  exact tensorRank_matMul_two_le

theorem main  :
    OpenTanuki.bilinearRank (Catalogue.cayleyDicksonMultiplication 2 ℂ) = 7 := by
  change algebraRank ℂ (StructAlg ℂ (Tensor.cayleyDickson ℂ 2)) = 7
  rw [OpenTanuki.Phase1.algebraRank_structAlg, ← CayleyDicksonAlgebras.structureTensor_quaternions,
    ← OpenTanuki.algebraRank_eq (Quaternions.basis ℂ)]
  exact le_antisymm algebraRank_le le_algebraRank

end CayleyDicksonAlgebras.R013449