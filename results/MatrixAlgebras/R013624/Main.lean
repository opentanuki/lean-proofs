import Catalogue.Maps.MatrixPermanent
import Catalogue.MatrixAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Catalogue.ProgramBuilder
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace MatrixAlgebras.R013624
open OpenTanuki Catalogue MvPolynomial

/-- Let `R` be a commutative ring of characteristic `2`. Then the permanent and the determinant of
the `n × n` matrix of variables are the same polynomial, since every sign of the determinant is `1`. -/
theorem permanent_eq_determinant (n : ℕ) (R : Type) [CommRing R] [CharP R 2] :
    matrixPermanent n R = matrixDeterminant n R := by
  funext o
  simp only [matrixPermanent, matrixDeterminant, Matrix.permanent, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, CharTwo.neg_eq]

/-- The determinant of the `3 × 3` matrix of variables, expanded along its last row. -/
theorem determinant_three (R : Type) [CommRing R] :
    matrixDeterminant 3 R 0 = ((X 1 * X 5 - X 2 * X 4) * X 6 + (X 2 * X 3 - X 0 * X 5) * X 7 +
      (X 0 * X 4 - X 1 * X 3) * X 8 : MvPolynomial (Fin 9) R) := by
  have e00 : (finProdFinEquiv ((0 : Fin 3), (0 : Fin 3)) : Fin (3 * 3)) = 0 := by decide
  have e01 : (finProdFinEquiv ((0 : Fin 3), (1 : Fin 3)) : Fin (3 * 3)) = 1 := by decide
  have e02 : (finProdFinEquiv ((0 : Fin 3), (2 : Fin 3)) : Fin (3 * 3)) = 2 := by decide
  have e10 : (finProdFinEquiv ((1 : Fin 3), (0 : Fin 3)) : Fin (3 * 3)) = 3 := by decide
  have e11 : (finProdFinEquiv ((1 : Fin 3), (1 : Fin 3)) : Fin (3 * 3)) = 4 := by decide
  have e12 : (finProdFinEquiv ((1 : Fin 3), (2 : Fin 3)) : Fin (3 * 3)) = 5 := by decide
  have e20 : (finProdFinEquiv ((2 : Fin 3), (0 : Fin 3)) : Fin (3 * 3)) = 6 := by decide
  have e21 : (finProdFinEquiv ((2 : Fin 3), (1 : Fin 3)) : Fin (3 * 3)) = 7 := by decide
  have e22 : (finProdFinEquiv ((2 : Fin 3), (2 : Fin 3)) : Fin (3 * 3)) = 8 := by decide
  simp only [matrixDeterminant, Matrix.det_fin_three, Matrix.of_apply, e00, e01, e02, e10, e11, e12,
    e20, e21, e22]
  ring

/-- Over every field of characteristic `2`, a straight-line program computes the permanent of a
`3 × 3` matrix, which is its determinant, with `9` products and `5` additions or subtractions. -/
theorem main (R : Type) [Field R] [CharP R 2] :
    OpenTanuki.StraightLine.totalComplexity (Catalogue.matrixPermanent 3 R) ≤ 14 := by
  rw [permanent_eq_determinant]
  have h0 := StraightLine.Reaches.inputs (F := R) (n := 9) StraightLine.Costs.total
  have h1 := h0.mul
    (Set.mem_range_self (1 : Fin 9))
    (Set.mem_range_self (5 : Fin 9))
  have h2 := h1.mul
    (Set.mem_insert_of_mem _ (Set.mem_range_self (2 : Fin 9)))
    (Set.mem_insert_of_mem _ (Set.mem_range_self (4 : Fin 9)))
  have h3 := h2.sub
    (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    (Set.mem_insert _ _)
  have h4 := h3.mul
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self (2 : Fin 9)))))
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self (3 : Fin 9)))))
  have h5 := h4.mul
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self (0 : Fin 9))))))
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self (5 : Fin 9))))))
  have h6 := h5.sub
    (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    (Set.mem_insert _ _)
  have h7 := h6.mul
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self (0 : Fin 9))))))))
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self (4 : Fin 9))))))))
  have h8 := h7.mul
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self (1 : Fin 9)))))))))
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self (3 : Fin 9)))))))))
  have h9 := h8.sub
    (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    (Set.mem_insert _ _)
  have h10 := h9.mul
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))))
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self (6 : Fin 9)))))))))))
  have h11 := h10.mul
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self (7 : Fin 9))))))))))))
  have h12 := h11.mul
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self (8 : Fin 9)))))))))))))
  have h13 := h12.add
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have h14 := h13.add
    (Set.mem_insert _ _)
    (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hc := h14.computableWithin (f := matrixDeterminant 3 R) (fun k => by
    rw [Fin.fin_one_eq_zero k, determinant_three]
    exact Set.mem_insert _ _)
  exact (Nat.sInf_le hc).trans (by simp [StraightLine.Costs.total])

end MatrixAlgebras.R013624