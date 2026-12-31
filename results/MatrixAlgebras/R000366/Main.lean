import Catalogue.Maps.MatrixMultiplicationOneLayerBoundary
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Catalogue.OneLayerBoundary
import OpenTanuki.Catalogue.StructuredMatMul

/-! The one-layer boundary of `⟨2, 3, 3⟩` with corner coefficient `1` has tensor rank, and so border rank, at most 13: on the rows `0, 1`, the columns `0, 2` of the first factor and the columns `0, 2` of the second it contains `⟨2, 2, 2⟩` minus the single term `x_00 y_00`, which six products compute, and each remaining term is one product. -/

namespace MatrixAlgebras.R000366
open OpenTanuki Catalogue SparseDecomposition

def termsPart0 : List (Term 6 9 6 ℤ) := [
  ⟨[(2, 1), (3, -1), (5, 1)], [(2, -1), (6, 1), (8, -1)], [(2, -1), (3, 1), (5, 1)]⟩,
  ⟨[(2, 1), (5, 1)], [(2, -1), (8, -1)], [(3, -1), (5, -1)]⟩,
  ⟨[(0, -1), (2, 1), (3, -1), (5, 1)], [(2, 1)], [(2, -1)]⟩,
  ⟨[(2, 1)], [(6, 1)], [(0, 1), (2, 1), (3, -1), (5, -1)]⟩,
  ⟨[(3, 1)], [(0, 1), (2, -1), (6, 1), (8, -1)], [(3, 1)]⟩,
  ⟨[(3, 1), (5, -1)], [(6, 1), (8, -1)], [(2, -1), (5, 1)]⟩,
  ⟨[(1, 1)], [(5, 1)], [(2, 1)]⟩,
  ⟨[(2, 1)], [(7, 1)], [(1, 1)]⟩,
  ⟨[(3, 1)], [(1, 1)], [(4, 1)]⟩,
  ⟨[(4, 1)], [(3, 1)], [(3, 1)]⟩,
  ⟨[(4, 1)], [(4, 1)], [(4, 1)]⟩,
  ⟨[(4, 1)], [(5, 1)], [(5, 1)]⟩,
  ⟨[(5, 1)], [(7, 1)], [(4, 1)]⟩
]

def terms : List (Term 6 9 6 ℤ) :=
  termsPart0

/-- The integer one-layer boundary tensor, listed slice by slice. -/
def target : Fin 6 → Slice 9 6 ℤ :=
  StructuredMatMul.denseSlices fun i j o => 1 * (Tensor.oneLayerBoundary ℤ 1 2 2 1) i j o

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

theorem length_terms : terms.length = 13 := by
  decide +kernel

theorem main (R : Type) [Field R] :
    OpenTanuki.bilinearBorderRank (Catalogue.matrixMultiplicationOneLayerBoundary R 1 2 2 (1 : R)) ≤ 13 := by
  rw [bilinearBorderRank_of_eval _ _ fun _ _ => rfl]
  refine (borderRank_le_tensorRank _).trans ?_
  have h := StructuredMatMul.tensorRank_le_of_check (Tensor.oneLayerBoundary ℤ 1 2 2 1) 1 terms
    checked R (by simp)
  have e : (fun i j o => ((Tensor.oneLayerBoundary ℤ 1 2 2 1 i j o : ℤ) : R)) =
      Tensor.oneLayerBoundary R 1 2 2 1 := by
    funext i j o
    exact (Tensor.oneLayerBoundary_eq_cast R 1 2 2 (lamZ := 1) (by simp) i j o).symm
  rw [e, length_terms] at h
  exact h

end MatrixAlgebras.R000366