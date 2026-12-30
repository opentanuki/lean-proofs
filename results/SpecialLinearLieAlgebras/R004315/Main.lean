import Mathlib.Basic.Complex.Basic
import Catalogue.Sl4LieAlgebra
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Catalogue.StructuredMatMul
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities

/-! The bracket of `sl_4` has border rank at most `70` over `ℂ`: fifty products of linear forms compute it, and border rank is at most tensor rank. -/

namespace SpecialLinearLieAlgebras.R004315
open OpenTanuki Catalogue SparseDecomposition

def termsPart0 : List (Term 15 15 15 ℤ) := [
  ⟨[(0, 1)], [(1, 1), (2, 1), (4, -1), (5, -1), (12, 2), (13, -1)], [(0, -1), (3, 1), (6, 1), (7, -1), (9, 1), (10, -1), (12, 1)]⟩,
  ⟨[(1, 1), (2, 1), (4, -1), (5, -1), (12, 2), (13, -1)], [(0, 1)], [(0, 1)]⟩,
  ⟨[(3, 1)], [(0, 1), (1, 1), (2, 1), (3, -1), (4, -1), (5, -1), (12, 2), (13, -1)], [(6, -1), (7, 1), (9, -1), (10, 1), (12, -1)]⟩,
  ⟨[(0, 1), (1, 1), (2, 1), (3, -1), (4, -1), (5, -1), (12, 2), (13, -1)], [(3, 1)], [(3, -1)]⟩,
  ⟨[(0, 1), (3, -1)], [(1, 1), (2, 1), (3, -1), (4, -1), (5, -1), (12, 2), (13, -1)], [(3, -1), (6, -1), (7, 1), (9, -1), (10, 1), (12, -1)]⟩,
  ⟨[(2, 1)], [(0, 1), (1, 1), (10, -1), (11, -1), (12, 1), (14, 1)], [(2, -1), (3, 1), (5, -1), (6, 1), (8, -1), (9, 1), (12, 1), (13, 1), (14, 1)]⟩,
  ⟨[(0, 1), (1, 1), (10, -1), (11, -1), (12, 1), (14, 1)], [(2, 1)], [(2, 1)]⟩,
  ⟨[(9, 1)], [(0, 1), (1, 1), (2, 1), (9, -1), (10, -1), (11, -1), (12, 1), (14, 1)], [(3, -1), (5, 1), (6, -1), (8, 1), (12, -1), (13, -1), (14, -1)]⟩,
  ⟨[(0, 1), (1, 1), (2, 1), (9, -1), (10, -1), (11, -1), (12, 1), (14, 1)], [(9, 1)], [(9, -1)]⟩,
  ⟨[(2, 1), (9, -1)], [(0, 1), (1, 1), (9, -1), (10, -1), (11, -1), (12, 1), (14, 1)], [(3, -1), (5, 1), (6, -1), (8, 1), (9, -1), (12, -1), (13, -1), (14, -1)]⟩,
  ⟨[(8, 1)], [(6, -1), (7, -1), (9, 1), (10, 1), (13, 1), (14, -2)], [(1, -1), (2, 1), (4, -1), (5, 1), (8, 1), (11, -1), (14, -1)]⟩,
  ⟨[(6, -1), (7, -1), (9, 1), (10, 1), (13, 1), (14, -2)], [(8, 1)], [(8, -1)]⟩,
  ⟨[(11, 1)], [(6, -1), (7, -1), (8, -1), (9, 1), (10, 1), (11, 1), (13, 1), (14, -2)], [(1, 1), (2, -1), (4, 1), (5, -1), (14, 1)]⟩,
  ⟨[(6, -1), (7, -1), (8, -1), (9, 1), (10, 1), (11, 1), (13, 1), (14, -2)], [(11, 1)], [(11, 1)]⟩,
  ⟨[(8, -1), (11, 1)], [(6, -1), (7, -1), (9, 1), (10, 1), (11, 1), (13, 1), (14, -2)], [(1, -1), (2, 1), (4, -1), (5, 1), (11, -1), (14, -1)]⟩,
  ⟨[(6, 1)], [(0, 1), (1, 1), (2, 1), (6, -1), (7, -1), (8, -1), (12, 1), (13, 1), (14, -1)], [(3, -1), (4, 1), (9, -1), (11, 1), (12, -1), (13, -1)]⟩,
  ⟨[(0, 1), (1, 1), (2, 1), (6, -1), (7, -1), (8, -1), (12, 1), (13, 1), (14, -1)], [(6, 1)], [(6, -1)]⟩,
  ⟨[(1, 1)], [(0, 1), (2, 1), (7, -1), (8, -1), (12, 1), (13, 1), (14, -1)], [(1, -1), (3, 1), (4, -1), (6, 1), (9, 1), (11, -1), (12, 1), (13, 1)]⟩,
  ⟨[(0, 1), (2, 1), (7, -1), (8, -1), (12, 1), (13, 1), (14, -1)], [(1, 1)], [(1, 1)]⟩,
  ⟨[(1, 1), (6, -1)], [(0, 1), (2, 1), (6, -1), (7, -1), (8, -1), (12, 1), (13, 1), (14, -1)], [(3, -1), (4, 1), (6, -1), (9, -1), (11, 1), (12, -1), (13, -1)]⟩,
  ⟨[(7, 1)], [(3, -1), (4, -1), (5, -1), (6, 1), (7, 1), (8, 1), (12, 1), (13, -2), (14, 1)], [(0, 1), (1, -1), (10, 1), (11, -1), (13, 1)]⟩,
  ⟨[(3, -1), (4, -1), (5, -1), (6, 1), (7, 1), (8, 1), (12, 1), (13, -2), (14, 1)], [(7, 1)], [(7, 1)]⟩,
  ⟨[(4, 1)], [(3, -1), (5, -1), (6, 1), (8, 1), (12, 1), (13, -2), (14, 1)], [(0, -1), (1, 1), (4, 1), (7, -1), (10, -1), (11, 1), (13, -1)]⟩,
  ⟨[(3, -1), (5, -1), (6, 1), (8, 1), (12, 1), (13, -2), (14, 1)], [(4, 1)], [(4, -1)]⟩,
  ⟨[(4, 1), (7, -1)], [(3, -1), (5, -1), (6, 1), (7, 1), (8, 1), (12, 1), (13, -2), (14, 1)], [(0, 1), (1, -1), (7, 1), (10, 1), (11, -1), (13, 1)]⟩,
  ⟨[(10, 1)], [(3, -1), (4, -1), (5, -1), (9, 1), (10, 1), (11, 1), (12, 1), (13, -1), (14, -1)], [(0, 1), (2, -1), (7, 1), (8, -1), (13, 1), (14, 1)]⟩,
  ⟨[(3, -1), (4, -1), (5, -1), (9, 1), (10, 1), (11, 1), (12, 1), (13, -1), (14, -1)], [(10, 1)], [(10, 1)]⟩,
  ⟨[(5, 1)], [(3, -1), (4, -1), (9, 1), (11, 1), (12, 1), (13, -1), (14, -1)], [(0, -1), (2, 1), (5, 1), (7, -1), (8, 1), (10, -1), (13, -1), (14, -1)]⟩,
  ⟨[(3, -1), (4, -1), (9, 1), (11, 1), (12, 1), (13, -1), (14, -1)], [(5, 1)], [(5, -1)]⟩,
  ⟨[(5, -1), (10, 1)], [(3, -1), (4, -1), (9, 1), (10, 1), (11, 1), (12, 1), (13, -1), (14, -1)], [(0, -1), (2, 1), (7, -1), (8, 1), (10, -1), (13, -1), (14, -1)]⟩,
  ⟨[(0, 1), (7, -1)], [(3, 1), (6, -1)], [(0, 1), (1, -1), (3, 1), (4, -1), (6, -1), (7, 1)]⟩,
  ⟨[(3, 1), (6, -1)], [(0, 1), (7, -1)], [(6, 1), (7, -1)]⟩,
  ⟨[(1, 1), (4, -1)], [(0, 1), (1, -1), (3, 1), (4, 1), (6, -1), (7, -1)], [(0, -1), (1, 1)]⟩,
  ⟨[(0, 1), (1, -1), (3, 1), (4, 1), (6, -1), (7, -1)], [(1, 1), (4, -1)], [(3, -1), (4, 1)]⟩,
  ⟨[(0, -1), (1, 1), (4, -1), (7, 1)], [(1, 1), (3, -1), (4, -1), (6, 1)], [(0, -1), (1, 1), (3, -1), (4, 1)]⟩,
  ⟨[(0, 1), (10, -1)], [(3, 1), (9, -1)], [(0, 1), (2, -1), (3, 1), (5, -1), (9, -1), (10, 1)]⟩,
  ⟨[(3, 1), (9, -1)], [(0, 1), (10, -1)], [(9, 1), (10, -1)]⟩,
  ⟨[(2, 1), (5, -1)], [(0, -1), (2, 1), (3, -1), (5, -1), (9, 1), (10, 1)], [(0, 1), (2, -1)]⟩,
  ⟨[(0, -1), (2, 1), (3, -1), (5, -1), (9, 1), (10, 1)], [(2, 1), (5, -1)], [(3, 1), (5, -1)]⟩,
  ⟨[(0, -1), (2, 1), (5, -1), (10, 1)], [(2, 1), (3, -1), (5, -1), (9, 1)], [(0, -1), (2, 1), (3, -1), (5, 1)]⟩
]

def termsPart1 : List (Term 15 15 15 ℤ) := [
  ⟨[(1, 1), (11, -1)], [(6, 1), (9, -1)], [(1, 1), (2, -1), (6, 1), (8, -1), (9, -1), (11, 1)]⟩,
  ⟨[(6, 1), (9, -1)], [(1, 1), (11, -1)], [(9, 1), (11, -1)]⟩,
  ⟨[(2, 1), (8, -1)], [(1, -1), (2, 1), (6, -1), (8, -1), (9, 1), (11, 1)], [(1, 1), (2, -1)]⟩,
  ⟨[(1, -1), (2, 1), (6, -1), (8, -1), (9, 1), (11, 1)], [(2, 1), (8, -1)], [(6, 1), (8, -1)]⟩,
  ⟨[(1, -1), (2, 1), (8, -1), (11, 1)], [(2, 1), (6, -1), (8, -1), (9, 1)], [(1, -1), (2, 1), (6, -1), (8, 1)]⟩,
  ⟨[(4, -1), (11, 1)], [(7, -1), (10, 1)], [(4, 1), (5, -1), (7, 1), (8, -1), (10, -1), (11, 1)]⟩,
  ⟨[(7, -1), (10, 1)], [(4, -1), (11, 1)], [(10, 1), (11, -1)]⟩,
  ⟨[(5, 1), (8, -1)], [(4, -1), (5, 1), (7, -1), (8, -1), (10, 1), (11, 1)], [(4, 1), (5, -1)]⟩,
  ⟨[(4, -1), (5, 1), (7, -1), (8, -1), (10, 1), (11, 1)], [(5, 1), (8, -1)], [(7, 1), (8, -1)]⟩,
  ⟨[(4, -1), (5, 1), (8, -1), (11, 1)], [(5, 1), (7, -1), (8, -1), (10, 1)], [(4, -1), (5, 1), (7, -1), (8, 1)]⟩
]

def terms : List (Term 15 15 15 ℤ) :=
  termsPart0 ++ termsPart1

/-- `1` times the integer structure tensor, listed slice by slice. -/
def target : Fin 15 → Slice 15 15 ℤ :=
  StructuredMatMul.denseSlices fun i j o => 1 * (Tensor.slBracket ℤ 4) i j o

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

theorem slice8 : checkSlice terms 8 (target 8) = true := by
  decide +kernel

theorem slice9 : checkSlice terms 9 (target 9) = true := by
  decide +kernel

theorem slice10 : checkSlice terms 10 (target 10) = true := by
  decide +kernel

theorem slice11 : checkSlice terms 11 (target 11) = true := by
  decide +kernel

theorem slice12 : checkSlice terms 12 (target 12) = true := by
  decide +kernel

theorem slice13 : checkSlice terms 13 (target 13) = true := by
  decide +kernel

theorem slice14 : checkSlice terms 14 (target 14) = true := by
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
  · exact slice8
  · exact slice9
  · exact slice10
  · exact slice11
  · exact slice12
  · exact slice13
  · exact slice14

theorem length_terms : terms.length = 50 := by
  decide +kernel

/-- Over every field, the structure tensor has tensor rank at most `50`. -/
theorem rank_le (F : Type) [Field F] : tensorRank ((Tensor.slBracket F 4)) ≤ 50 := by
  have h := StructuredMatMul.tensorRank_le_of_check ((Tensor.slBracket ℤ 4)) 1 terms checked F (by simp)
  have e : (fun i j o => ((((Tensor.slBracket ℤ 4)) i j o : ℤ) : F)) = (Tensor.slBracket F 4) := by
    funext a b c
    exact (Tensor.slBracket_eq_cast F 4 a b c).symm
  rwa [e, length_terms] at h

theorem main  :
    OpenTanuki.bilinearBorderRank (Catalogue.sl4LieBracket ℂ) ≤ 70 := by
  refine (OpenTanuki.Phase1.bilinearBorderRank_structAlg _).trans_le ?_
  exact (borderRank_le_tensorRank _).trans ((rank_le ℂ).trans (by norm_num))

end SpecialLinearLieAlgebras.R004315