import Catalogue.Maps.MatrixMultiplicationOneLayerBoundary
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Catalogue.OneLayerBoundary
import OpenTanuki.Catalogue.StructuredMatMul

/-! The one-layer boundary of `⟨2, 4, 4⟩` with corner coefficient `1` has tensor rank, and so border rank, at most 22: on the rows `0, 1`, the columns `0, 3` of the first factor and the columns `0, 3` of the second it contains `⟨2, 2, 2⟩` minus the single term `x_00 y_00`, which six products compute, and each remaining term is one product. -/

namespace MatrixAlgebras.R000406
open OpenTanuki Catalogue SparseDecomposition

def termsPart0 : List (Term 8 16 8 ℤ) := [
  ⟨[(3, 1), (4, -1), (7, 1)], [(3, -1), (12, 1), (15, -1)], [(3, -1), (4, 1), (7, 1)]⟩,
  ⟨[(3, 1), (7, 1)], [(3, -1), (15, -1)], [(4, -1), (7, -1)]⟩,
  ⟨[(0, -1), (3, 1), (4, -1), (7, 1)], [(3, 1)], [(3, -1)]⟩,
  ⟨[(3, 1)], [(12, 1)], [(0, 1), (3, 1), (4, -1), (7, -1)]⟩,
  ⟨[(4, 1)], [(0, 1), (3, -1), (12, 1), (15, -1)], [(4, 1)]⟩,
  ⟨[(4, 1), (7, -1)], [(12, 1), (15, -1)], [(3, -1), (7, 1)]⟩,
  ⟨[(1, 1)], [(7, 1)], [(3, 1)]⟩,
  ⟨[(2, 1)], [(11, 1)], [(3, 1)]⟩,
  ⟨[(3, 1)], [(13, 1)], [(1, 1)]⟩,
  ⟨[(3, 1)], [(14, 1)], [(2, 1)]⟩,
  ⟨[(4, 1)], [(1, 1)], [(5, 1)]⟩,
  ⟨[(4, 1)], [(2, 1)], [(6, 1)]⟩,
  ⟨[(5, 1)], [(4, 1)], [(4, 1)]⟩,
  ⟨[(5, 1)], [(5, 1)], [(5, 1)]⟩,
  ⟨[(5, 1)], [(6, 1)], [(6, 1)]⟩,
  ⟨[(5, 1)], [(7, 1)], [(7, 1)]⟩,
  ⟨[(6, 1)], [(8, 1)], [(4, 1)]⟩,
  ⟨[(6, 1)], [(9, 1)], [(5, 1)]⟩,
  ⟨[(6, 1)], [(10, 1)], [(6, 1)]⟩,
  ⟨[(6, 1)], [(11, 1)], [(7, 1)]⟩,
  ⟨[(7, 1)], [(13, 1)], [(5, 1)]⟩,
  ⟨[(7, 1)], [(14, 1)], [(6, 1)]⟩
]

def terms : List (Term 8 16 8 ℤ) :=
  termsPart0

/-- The integer one-layer boundary tensor, listed slice by slice. -/
def target : Fin 8 → Slice 16 8 ℤ :=
  StructuredMatMul.denseSlices fun i j o => 1 * (Tensor.oneLayerBoundary ℤ 1 3 3 1) i j o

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

theorem slice6 : checkSlice terms 6 (target 6) = true := by
  decide +kernel

theorem slice7 : checkSlice terms 7 (target 7) = true := by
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
  · exact slice6
  · exact slice7

theorem length_terms : terms.length = 22 := by
  decide +kernel

theorem main (R : Type) [Field R] :
    OpenTanuki.bilinearBorderRank (Catalogue.matrixMultiplicationOneLayerBoundary R 1 3 3 (1 : R)) ≤ 22 := by
  rw [bilinearBorderRank_of_eval _ _ fun _ _ => rfl]
  refine (borderRank_le_tensorRank _).trans ?_
  have h := StructuredMatMul.tensorRank_le_of_check (Tensor.oneLayerBoundary ℤ 1 3 3 1) 1 terms
    checked R (by simp)
  have e : (fun i j o => ((Tensor.oneLayerBoundary ℤ 1 3 3 1 i j o : ℤ) : R)) =
      Tensor.oneLayerBoundary R 1 3 3 1 := by
    funext i j o
    exact (Tensor.oneLayerBoundary_eq_cast R 1 3 3 (lamZ := 1) (by simp) i j o).symm
  rw [e, length_terms] at h
  exact h

end MatrixAlgebras.R000406