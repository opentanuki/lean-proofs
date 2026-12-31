import Catalogue.UpperTriangularMatrixAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Catalogue.RankHelpers.MoreInstances
import OpenTanuki.Bilinear.NaiveBounds

namespace UpperTriangularMatrixAlgebras.R014432
open OpenTanuki Catalogue

section Coordinates

variable {R : Type} [CommRing R]

/-- An upper triangular `3 × 3` matrix in terms of its six coordinates. -/
theorem mat_eq (x : UpperTriangularMatrixAlgebras 3 R) :
    (x : Matrix (Fin 3) (Fin 3) R) =
      !![(UpperTriangularMatrixAlgebras.basis 3 R).repr x 0, (UpperTriangularMatrixAlgebras.basis 3 R).repr x 1,
           (UpperTriangularMatrixAlgebras.basis 3 R).repr x 2;
         0, (UpperTriangularMatrixAlgebras.basis 3 R).repr x 3, (UpperTriangularMatrixAlgebras.basis 3 R).repr x 4;
         0, 0, (UpperTriangularMatrixAlgebras.basis 3 R).repr x 5] := by
  have hx : (x : Matrix (Fin 3) (Fin 3) R).BlockTriangular id := x.2
  have r : ∀ (i j : Fin 3) (h : i ≤ j) (k : Fin (3 * (3 + 1) / 2)),
      upperCoord 3 i j h = k →
        (UpperTriangularMatrixAlgebras.basis 3 R).repr x k = (x : Matrix (Fin 3) (Fin 3) R) i j :=
    fun i j h k hk => hk ▸ UpperTriangularMatrixAlgebras.basis_repr 3 R x i j h
  ext i j
  fin_cases i <;> fin_cases j
  · exact (r 0 0 (by decide) 0 (by decide)).symm
  · exact (r 0 1 (by decide) 1 (by decide)).symm
  · exact (r 0 2 (by decide) 2 (by decide)).symm
  · exact hx (show (0 : Fin 3) < 1 by decide)
  · exact (r 1 1 (by decide) 3 (by decide)).symm
  · exact (r 1 2 (by decide) 4 (by decide)).symm
  · exact hx (show (0 : Fin 3) < 2 by decide)
  · exact hx (show (1 : Fin 3) < 2 by decide)
  · exact (r 2 2 (by decide) 5 (by decide)).symm

/-- The coordinate `k` as a linear form. -/
noncomputable abbrev co (k : Fin (3 * (3 + 1) / 2)) : UpperTriangularMatrixAlgebras 3 R →ₗ[R] R :=
  (UpperTriangularMatrixAlgebras.basis 3 R).coord k

/-- The first factors of the seven products. -/
noncomputable def fa : Fin 7 → UpperTriangularMatrixAlgebras 3 R →ₗ[R] R :=
  ![co 0 - co 3 + co 1, co 1, co 3 - co 5 + co 4, co 4, co 0 - co 3 + co 1 - co 4,
    co 3 - co 5 + co 4 - co 1, co 2]

/-- The second factors of the seven products. -/
noncomputable def fb : Fin 7 → UpperTriangularMatrixAlgebras 3 R →ₗ[R] R :=
  ![co 1, co 0 - co 3 + co 1, co 4, co 3 - co 5 + co 4, co 1 + co 2, co 4 - co 2, co 0 - co 5]

/-- The output vectors of the seven products. -/
noncomputable def fc : Fin 7 → UpperTriangularMatrixAlgebras 3 R :=
  ![UpperTriangularMatrixAlgebras.basis 3 R 1 - UpperTriangularMatrixAlgebras.basis 3 R 2, -UpperTriangularMatrixAlgebras.basis 3 R 1,
    UpperTriangularMatrixAlgebras.basis 3 R 4 + UpperTriangularMatrixAlgebras.basis 3 R 2, -UpperTriangularMatrixAlgebras.basis 3 R 4,
    UpperTriangularMatrixAlgebras.basis 3 R 2, -UpperTriangularMatrixAlgebras.basis 3 R 2, -UpperTriangularMatrixAlgebras.basis 3 R 2]

set_option linter.unusedSimpArgs false in
/-- The seven products compute the commutator `xy - yx`. -/
theorem commutator_eq (x y : UpperTriangularMatrixAlgebras 3 R) :
    upperTriangularMatrixCommutator 3 R x y = ∑ i : Fin 7, (fa i x * fb i y) • fc i := by
  change x * y - y * x = _
  apply Subtype.ext
  simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, AddSubmonoidClass.coe_finsetSum,
    Subalgebra.coe_smul]
  rw [mat_eq x, mat_eq y]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, fa, fb, fc, mat_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, Module.Basis.repr_self, Finsupp.single_apply, co,
      Module.Basis.coord_apply] <;> ring

end Coordinates

/-- Seven products compute the commutator of two upper triangular `3 × 3` matrices. -/
theorem main (R : Type) [CommRing R] [StrongRankCondition R] :
    OpenTanuki.bilinearRank (Catalogue.upperTriangularMatrixCommutator 3 R) ≤ 7 := by
  have h := bilinearRank_le_card_of_eq_sum (Finset.univ : Finset (Fin 7))
    (f := upperTriangularMatrixCommutator 3 R) (fa (R := R)) (fb (R := R)) (fc (R := R))
    commutator_eq
  rwa [Finset.card_univ, Fintype.card_fin] at h

end UpperTriangularMatrixAlgebras.R014432