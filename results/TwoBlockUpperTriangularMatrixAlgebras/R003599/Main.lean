import Catalogue.TwoBlockUpperTriangularMatrixAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Mathlib.Data.Complex.Basic
import OpenTanuki.Bilinear.Substitution
import OpenTanuki.Bilinear.Quantities

/-! Border rank is at most tensor rank, so the following bound on the tensor rank bounds the border rank. Multiplication in the algebra `T_{1,2}(ℂ)` of block upper triangular matrices `((a, b), (0, C))`
with `a` of size `1 × 1`, `b` of size `1 × 2` and `C` of size `2 × 2` has tensor rank at most `14`:
one product for `aa'`, six for `ab' + bC'`, and Strassen's seven for `CC'`. -/

namespace TwoBlockUpperTriangularMatrixAlgebras.R003599
open OpenTanuki Catalogue Module

/-- The entry `(i, j)` of a block upper triangular matrix, as a linear form. -/
noncomputable def ent (i j : Fin 3) : TwoBlockUpperTriangularMatrixAlgebras 1 2 ℂ →ₗ[ℂ] ℂ :=
  (Matrix.entryLinearMap ℂ ℂ i j) ∘ₗ
    (Matrix.blockTriangularSubalgebra ℂ ℂ fun i : Fin (1 + 2) => decide (1 ≤ (i : ℕ))).val.toLinearMap

/-- The matrix unit `E_ij` of `T_{1,2}`, for `i < 1` or `j ≥ 1`. -/
noncomputable def E (i j : Fin 3) (h : (i : ℕ) < 1 ∨ 1 ≤ (j : ℕ) := by decide) :
    TwoBlockUpperTriangularMatrixAlgebras 1 2 ℂ :=
  TwoBlockUpperTriangularMatrixAlgebras.basis 1 2 ℂ (twoBlockCoord 1 2 i j h)

theorem E_val (i j : Fin 3) (h : (i : ℕ) < 1 ∨ 1 ≤ (j : ℕ)) :
    ((E i j h : TwoBlockUpperTriangularMatrixAlgebras 1 2 ℂ) : Matrix (Fin 3) (Fin 3) ℂ) =
      Matrix.single i j 1 :=
  TwoBlockUpperTriangularMatrixAlgebras.basis_apply 1 2 ℂ i j h

noncomputable def fa : Fin 14 → TwoBlockUpperTriangularMatrixAlgebras 1 2 ℂ →ₗ[ℂ] ℂ :=
  ![ent 0 0, ent 0 0, ent 0 1, ent 0 2, ent 0 0, ent 0 1, ent 0 2,
    ent 1 1 + ent 2 2, ent 2 1 + ent 2 2, ent 1 1, ent 2 2, ent 1 1 + ent 1 2,
    ent 2 1 - ent 1 1, ent 1 2 - ent 2 2]

noncomputable def fb : Fin 14 → TwoBlockUpperTriangularMatrixAlgebras 1 2 ℂ →ₗ[ℂ] ℂ :=
  ![ent 0 0, ent 0 1, ent 1 1, ent 2 1, ent 0 2, ent 1 2, ent 2 2,
    ent 1 1 + ent 2 2, ent 1 1, ent 1 2 - ent 2 2, ent 2 1 - ent 1 1, ent 2 2,
    ent 1 1 + ent 1 2, ent 2 1 + ent 2 2]

noncomputable def fc : Fin 14 → TwoBlockUpperTriangularMatrixAlgebras 1 2 ℂ :=
  ![E 0 0, E 0 1, E 0 1, E 0 1, E 0 2, E 0 2, E 0 2,
    E 1 1 + E 2 2, E 2 1 - E 2 2, E 1 2 + E 2 2, E 1 1 + E 2 1, E 1 2 - E 1 1,
    E 2 2, E 1 1]

theorem rank_main  :
    OpenTanuki.bilinearRank (Catalogue.twoBlockUpperTriangularMatrixMultiplication 1 2 ℂ) ≤ 14 := by
  have h := bilinearRank_le_of_sum (Finset.univ : Finset (Fin 14))
    (f := Catalogue.twoBlockUpperTriangularMatrixMultiplication 1 2 ℂ) fa fb fc (by
      intro x y
      have hx10 : x.1 1 0 = 0 := x.2 (by decide)
      have hx20 : x.1 2 0 = 0 := x.2 (by decide)
      have hy10 : y.1 1 0 = 0 := y.2 (by decide)
      have hy20 : y.1 2 0 = 0 := y.2 (by decide)
      apply Subtype.ext
      ext r s
      simp only [Catalogue.twoBlockUpperTriangularMatrixMultiplication, LinearMap.mul_apply',
        Subalgebra.coe_mul, Fin.sum_univ_succ, Fin.sum_univ_zero, Subalgebra.coe_add,
        Matrix.add_apply, fa, fb, fc, Matrix.cons_val_zero, Matrix.cons_val_succ]
      fin_cases r <;> fin_cases s <;> simp [ent, E_val, Matrix.mul_apply, Fin.sum_univ_succ, hx10, hx20, hy10, hy20] <;> ring)
  simpa using h

theorem main  :
    OpenTanuki.bilinearBorderRank (Catalogue.twoBlockUpperTriangularMatrixMultiplication 1 2 ℂ) ≤ 14 := by
  exact (OpenTanuki.bilinearBorderRank_le_bilinearRank _).trans ((rank_main ))

end TwoBlockUpperTriangularMatrixAlgebras.R003599