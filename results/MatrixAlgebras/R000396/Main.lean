import Catalogue.Maps.MatrixMultiplicationOneLayerBoundary
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Catalogue.OneLayerBoundary
import OpenTanuki.Catalogue.StructuredMatMul

/-! The one-layer boundary of `⟨2, 3, 6⟩` with corner coefficient `1` has tensor rank, and so border rank, at most 25: on the rows `0, 1`, the columns `0, 2` of the first factor and the columns `0, 5` of the second it contains `⟨2, 2, 2⟩` minus the single term `x_00 y_00`, which six products compute, and each remaining term is one product. -/

namespace MatrixAlgebras.R000396
open OpenTanuki Catalogue SparseDecomposition

def termsPart0 : List (Term 6 18 12 ℤ) := [
  ⟨[(2, 1), (3, -1), (5, 1)], [(5, -1), (12, 1), (17, -1)], [(5, -1), (6, 1), (11, 1)]⟩,
  ⟨[(2, 1), (5, 1)], [(5, -1), (17, -1)], [(6, -1), (11, -1)]⟩,
  ⟨[(0, -1), (2, 1), (3, -1), (5, 1)], [(5, 1)], [(5, -1)]⟩,
  ⟨[(2, 1)], [(12, 1)], [(0, 1), (5, 1), (6, -1), (11, -1)]⟩,
  ⟨[(3, 1)], [(0, 1), (5, -1), (12, 1), (17, -1)], [(6, 1)]⟩,
  ⟨[(3, 1), (5, -1)], [(12, 1), (17, -1)], [(5, -1), (11, 1)]⟩,
  ⟨[(1, 1)], [(11, 1)], [(5, 1)]⟩,
  ⟨[(2, 1)], [(13, 1)], [(1, 1)]⟩,
  ⟨[(2, 1)], [(14, 1)], [(2, 1)]⟩,
  ⟨[(2, 1)], [(15, 1)], [(3, 1)]⟩,
  ⟨[(2, 1)], [(16, 1)], [(4, 1)]⟩,
  ⟨[(3, 1)], [(1, 1)], [(7, 1)]⟩,
  ⟨[(3, 1)], [(2, 1)], [(8, 1)]⟩,
  ⟨[(3, 1)], [(3, 1)], [(9, 1)]⟩,
  ⟨[(3, 1)], [(4, 1)], [(10, 1)]⟩,
  ⟨[(4, 1)], [(6, 1)], [(6, 1)]⟩,
  ⟨[(4, 1)], [(7, 1)], [(7, 1)]⟩,
  ⟨[(4, 1)], [(8, 1)], [(8, 1)]⟩,
  ⟨[(4, 1)], [(9, 1)], [(9, 1)]⟩,
  ⟨[(4, 1)], [(10, 1)], [(10, 1)]⟩,
  ⟨[(4, 1)], [(11, 1)], [(11, 1)]⟩,
  ⟨[(5, 1)], [(13, 1)], [(7, 1)]⟩,
  ⟨[(5, 1)], [(14, 1)], [(8, 1)]⟩,
  ⟨[(5, 1)], [(15, 1)], [(9, 1)]⟩,
  ⟨[(5, 1)], [(16, 1)], [(10, 1)]⟩
]

def terms : List (Term 6 18 12 ℤ) :=
  termsPart0

/-- The integer one-layer boundary tensor, listed slice by slice. -/
def target : Fin 6 → Slice 18 12 ℤ :=
  StructuredMatMul.denseSlices fun i j o => 1 * (Tensor.oneLayerBoundary ℤ 1 2 5 1) i j o

theorem slice0 : checkSlice terms 0 (target 0) = true := by
  decide +kernel

theorem slice1 : checkSlice terms 1 (target 1) = true := by
  decide +kernel

theorem slice2 : checkSlice terms 2 (target 2) = true := by
  decide +kernel

theorem slice3 : checkSlice terms 3 (target 3) = true := by
  decide +kernel

theorem slice4 : checkSlice terms 4 (target 4) = true := by
  decide +kernel

theorem slice5 : checkSlice terms 5 (target 5) = true := by
  decide +kernel

theorem checked : check terms target = true := by
  rw [check_eq_true_iff]
  intro i
  fin_cases i
  · exact slice0
  · exact slice1
  · exact slice2
  · exact slice3
  · exact slice4
  · exact slice5

theorem length_terms : terms.length = 25 := by
  decide +kernel

theorem main (R : Type) [Field R] :
    OpenTanuki.bilinearBorderRank (Catalogue.matrixMultiplicationOneLayerBoundary R 1 2 5 (1 : R)) ≤ 25 := by
  rw [bilinearBorderRank_of_eval _ _ fun _ _ => rfl]
  refine (borderRank_le_tensorRank _).trans ?_
  have h := StructuredMatMul.tensorRank_le_of_check (Tensor.oneLayerBoundary ℤ 1 2 5 1) 1 terms
    checked R (by simp)
  have e : (fun i j o => ((Tensor.oneLayerBoundary ℤ 1 2 5 1 i j o : ℤ) : R)) =
      Tensor.oneLayerBoundary R 1 2 5 1 := by
    funext i j o
    exact (Tensor.oneLayerBoundary_eq_cast R 1 2 5 (lamZ := 1) (by simp) i j o).symm
  rw [e, length_terms] at h
  exact h

end MatrixAlgebras.R000396