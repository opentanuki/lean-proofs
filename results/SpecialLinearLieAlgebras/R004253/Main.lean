import Mathlib.Basic.Complex.Basic
import Catalogue.Sl3LieAlgebra
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Catalogue.StructuredMatMul
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities

/-! The bracket of `sl_3` has border rank at most `20` over `ℂ`: twenty products of linear forms compute it, and border rank is at most tensor rank. -/

namespace SpecialLinearLieAlgebras.R004253
open OpenTanuki Catalogue SparseDecomposition

def termsPart0 : List (Term 8 8 8 ℤ) := [
  ⟨[(4, -1), (5, 1)], [(2, -1), (3, 1)], [(0, 1), (1, -1), (2, 1), (3, 1), (4, -1), (5, -1)]⟩,
  ⟨[(2, -1), (3, 1)], [(4, -1), (5, 1)], [(2, -1), (4, 1)]⟩,
  ⟨[(0, 1), (1, -1), (4, -1), (5, 1)], [(0, -1), (1, 1), (2, -1), (3, 1)], [(0, -1), (1, 1), (3, -1), (5, 1)]⟩,
  ⟨[(0, 1), (1, -1), (2, 1), (3, -1), (4, -1), (5, 1)], [(0, -1), (1, 1)], [(1, -1), (3, 1)]⟩,
  ⟨[(0, -1), (1, 1)], [(0, 1), (1, -1), (2, 1), (3, -1), (4, -1), (5, 1)], [(0, 1), (5, -1)]⟩,
  ⟨[(2, 1)], [(0, 1)], [(0, -1), (1, -1), (2, 1), (3, 1), (6, -1)]⟩,
  ⟨[(0, 1)], [(2, 1)], [(1, 1), (3, -1), (6, 1)]⟩,
  ⟨[(2, -1), (4, -1), (5, 1), (6, -2), (7, 1)], [(0, 1), (4, -1), (5, 1), (6, -2), (7, 1)], [(0, -1), (2, 1)]⟩,
  ⟨[(0, 1), (2, -1), (4, -1), (5, 1), (6, -2), (7, 1)], [(4, -1), (5, 1), (6, -2), (7, 1)], [(0, 1)]⟩,
  ⟨[(4, -1), (5, 1), (6, -2), (7, 1)], [(0, 1), (2, -1), (4, -1), (5, 1), (6, -2), (7, 1)], [(2, -1)]⟩,
  ⟨[(5, 1)], [(3, 1)], [(2, -1), (3, -1), (4, 1), (5, 1), (7, -1)]⟩,
  ⟨[(3, 1)], [(5, 1)], [(2, 1), (4, -1), (7, 1)]⟩,
  ⟨[(0, 1), (1, -1), (5, 1), (6, -1), (7, 2)], [(0, 1), (1, -1), (3, -1), (6, -1), (7, 2)], [(3, -1), (5, 1)]⟩,
  ⟨[(0, 1), (1, -1), (3, -1), (5, 1), (6, -1), (7, 2)], [(0, 1), (1, -1), (6, -1), (7, 2)], [(3, 1)]⟩,
  ⟨[(0, 1), (1, -1), (6, -1), (7, 2)], [(0, 1), (1, -1), (3, -1), (5, 1), (6, -1), (7, 2)], [(5, -1)]⟩,
  ⟨[(1, 1)], [(4, 1)], [(0, 1), (1, 1), (4, -1), (5, -1), (6, 1), (7, 1)]⟩,
  ⟨[(4, 1)], [(1, 1)], [(0, -1), (5, 1), (6, -1), (7, -1)]⟩,
  ⟨[(1, -1), (2, 1), (3, -1), (6, 1), (7, 1)], [(2, 1), (3, -1), (4, 1), (6, 1), (7, 1)], [(1, 1), (4, -1)]⟩,
  ⟨[(1, -1), (2, 1), (3, -1), (4, 1), (6, 1), (7, 1)], [(2, 1), (3, -1), (6, 1), (7, 1)], [(4, 1)]⟩,
  ⟨[(2, 1), (3, -1), (6, 1), (7, 1)], [(1, -1), (2, 1), (3, -1), (4, 1), (6, 1), (7, 1)], [(1, -1)]⟩
]

def terms : List (Term 8 8 8 ℤ) :=
  termsPart0

/-- `1` times the integer structure tensor, listed slice by slice. -/
def target : Fin 8 → Slice 8 8 ℤ :=
  StructuredMatMul.denseSlices fun i j o => 1 * (Tensor.slBracket ℤ 3) i j o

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

theorem length_terms : terms.length = 20 := by
  decide +kernel

/-- Over every field, the structure tensor has tensor rank at most `20`. -/
theorem rank_le (F : Type) [Field F] : tensorRank ((Tensor.slBracket F 3)) ≤ 20 := by
  have h := StructuredMatMul.tensorRank_le_of_check ((Tensor.slBracket ℤ 3)) 1 terms checked F (by simp)
  have e : (fun i j o => ((((Tensor.slBracket ℤ 3)) i j o : ℤ) : F)) = (Tensor.slBracket F 3) := by
    funext a b c
    exact (Tensor.slBracket_eq_cast F 3 a b c).symm
  rwa [e, length_terms] at h

theorem main  :
    OpenTanuki.bilinearBorderRank (Catalogue.sl3LieBracket ℂ) ≤ 20 := by
  refine (OpenTanuki.Phase1.bilinearBorderRank_structAlg _).trans_le ?_
  exact (borderRank_le_tensorRank _).trans ((rank_le ℂ).trans (by norm_num))

end SpecialLinearLieAlgebras.R004253