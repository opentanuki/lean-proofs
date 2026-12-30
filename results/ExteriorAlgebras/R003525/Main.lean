import Mathlib.Basic.Complex.Basic
import Catalogue.ExteriorAlgebras
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Catalogue.StructuredMatMul

/-! The exterior product of `Λ(ℂ^4)` has tensor rank at most `81`: fifty-six products of linear
forms compute it. -/

namespace ExteriorAlgebras.R003525
open OpenTanuki Catalogue SparseDecomposition

def termsPart0 : List (Term 16 16 16 ℤ) := [
  ⟨[(0, 1)], [(0, 1)], [(0, 1)]⟩,
  ⟨[(0, 1)], [(15, 1)], [(15, 1)]⟩,
  ⟨[(15, 1)], [(0, 1)], [(15, 1)]⟩,
  ⟨[(0, 1), (1, -1)], [(1, 1)], [(1, 1), (3, -1), (5, -1), (7, 1), (9, -1), (11, 1), (13, 1), (15, -1)]⟩,
  ⟨[(1, 1)], [(0, 1), (1, 1)], [(1, 1)]⟩,
  ⟨[(0, 1), (2, -1)], [(2, 1)], [(2, 1), (3, 1), (6, -1), (7, -1), (10, -1), (11, -1), (14, 1), (15, 1)]⟩,
  ⟨[(2, 1)], [(0, 1), (2, 1)], [(2, 1)]⟩,
  ⟨[(0, 1), (3, -1)], [(3, 1)], [(3, 1), (7, 1), (11, 1), (15, 1)]⟩,
  ⟨[(3, 1)], [(0, 1), (3, 1)], [(3, 1)]⟩,
  ⟨[(0, 1), (4, -1)], [(4, 1)], [(4, 1), (5, 1), (6, 1), (7, 1), (12, -1), (13, -1), (14, -1), (15, -1)]⟩,
  ⟨[(4, 1)], [(0, 1), (4, 1)], [(4, 1)]⟩,
  ⟨[(0, 1), (5, -1)], [(5, 1)], [(5, 1), (7, -1), (13, 1), (15, -1)]⟩,
  ⟨[(5, 1)], [(0, 1), (5, 1)], [(5, 1)]⟩,
  ⟨[(0, 1), (6, -1)], [(6, 1)], [(6, 1), (7, 1), (14, 1), (15, 1)]⟩,
  ⟨[(6, 1)], [(0, 1), (6, 1)], [(6, 1)]⟩,
  ⟨[(0, 1), (7, -1)], [(7, 1)], [(7, 1), (15, -1)]⟩,
  ⟨[(7, 1)], [(0, 1), (7, 1)], [(7, 1)]⟩,
  ⟨[(0, 1), (8, -1)], [(8, 1)], [(8, 1), (9, 1), (10, 1), (11, 1), (12, 1), (13, 1), (14, 1), (15, 1)]⟩,
  ⟨[(8, 1)], [(0, 1), (8, 1)], [(8, 1)]⟩,
  ⟨[(0, 1), (9, -1)], [(9, 1)], [(9, 1), (11, -1), (13, -1), (15, 1)]⟩,
  ⟨[(9, 1)], [(0, 1), (9, 1)], [(9, 1)]⟩,
  ⟨[(0, 1), (10, -1)], [(10, 1)], [(10, 1), (11, 1), (14, -1), (15, -1)]⟩,
  ⟨[(10, 1)], [(0, 1), (10, 1)], [(10, 1)]⟩,
  ⟨[(0, 1), (11, -1)], [(11, 1)], [(11, 1), (15, 1)]⟩,
  ⟨[(11, 1)], [(0, 1), (11, 1)], [(11, 1)]⟩,
  ⟨[(0, 1), (12, -1)], [(12, 1)], [(12, 1), (13, 1), (14, 1), (15, 1)]⟩,
  ⟨[(12, 1)], [(0, 1), (12, 1)], [(12, 1)]⟩,
  ⟨[(0, 1), (13, -1)], [(13, 1)], [(13, 1), (15, -1)]⟩,
  ⟨[(13, 1)], [(0, 1), (13, 1)], [(13, 1)]⟩,
  ⟨[(0, 1), (14, -1)], [(14, 1)], [(14, 1), (15, 1)]⟩,
  ⟨[(14, 1)], [(0, 1), (14, 1)], [(14, 1)]⟩,
  ⟨[(0, -1), (1, 1), (2, 1)], [(1, 1), (2, -1)], [(3, -1)]⟩,
  ⟨[(0, -1), (1, 1), (4, 1)], [(1, 1), (4, -1)], [(5, -1)]⟩,
  ⟨[(0, -1), (1, 1), (6, 1)], [(1, 1), (6, 1)], [(7, 1)]⟩,
  ⟨[(0, -1), (1, 1), (8, 1)], [(1, 1), (8, -1)], [(9, -1)]⟩,
  ⟨[(0, -1), (1, 1), (10, 1)], [(1, 1), (10, 1)], [(11, 1)]⟩,
  ⟨[(0, -1), (1, 1), (12, 1)], [(1, 1), (12, 1)], [(13, 1)]⟩,
  ⟨[(0, -1), (1, 1), (14, 1)], [(1, 1), (14, -1)], [(15, -1)]⟩,
  ⟨[(0, -1), (2, 1), (4, 1)], [(2, 1), (4, -1)], [(6, -1)]⟩,
  ⟨[(0, -1), (2, 1), (5, 1)], [(2, 1), (5, 1)], [(7, -1)]⟩
]

def termsPart1 : List (Term 16 16 16 ℤ) := [
  ⟨[(0, -1), (2, 1), (8, 1)], [(2, 1), (8, -1)], [(10, -1)]⟩,
  ⟨[(0, -1), (2, 1), (9, 1)], [(2, 1), (9, 1)], [(11, -1)]⟩,
  ⟨[(0, -1), (2, 1), (12, 1)], [(2, 1), (12, 1)], [(14, 1)]⟩,
  ⟨[(0, -1), (2, 1), (13, 1)], [(2, 1), (13, -1)], [(15, 1)]⟩,
  ⟨[(0, -1), (3, 1), (4, 1)], [(3, 1), (4, 1)], [(7, 1)]⟩,
  ⟨[(0, -1), (3, 1), (8, 1)], [(3, 1), (8, 1)], [(11, 1)]⟩,
  ⟨[(0, -1), (3, 1), (12, 1)], [(3, 1), (12, 1)], [(15, 1)]⟩,
  ⟨[(0, -1), (4, 1), (8, 1)], [(4, 1), (8, -1)], [(12, -1)]⟩,
  ⟨[(0, -1), (4, 1), (9, 1)], [(4, 1), (9, 1)], [(13, -1)]⟩,
  ⟨[(0, -1), (4, 1), (10, 1)], [(4, 1), (10, 1)], [(14, -1)]⟩,
  ⟨[(0, -1), (4, 1), (11, 1)], [(4, 1), (11, -1)], [(15, -1)]⟩,
  ⟨[(0, -1), (5, 1), (8, 1)], [(5, 1), (8, 1)], [(13, 1)]⟩,
  ⟨[(0, -1), (5, 1), (10, 1)], [(5, 1), (10, 1)], [(15, -1)]⟩,
  ⟨[(0, -1), (6, 1), (8, 1)], [(6, 1), (8, 1)], [(14, 1)]⟩,
  ⟨[(0, -1), (6, 1), (9, 1)], [(6, 1), (9, 1)], [(15, 1)]⟩,
  ⟨[(0, -1), (7, 1), (8, 1)], [(7, 1), (8, -1)], [(15, -1)]⟩
]

def terms : List (Term 16 16 16 ℤ) :=
  termsPart0 ++ termsPart1

/-- `1` times the integer structure tensor, listed slice by slice. -/
def target : Fin 16 → Slice 16 16 ℤ :=
  StructuredMatMul.denseSlices fun i j o => 1 * (ExteriorAlgebras.tensor 4 ℤ) i j o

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

theorem slice15 : checkSlice terms 15 (target 15) = true := by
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
  · exact slice15

theorem length_terms : terms.length = 56 := by
  decide +kernel

theorem tensor_cast (F : Type) [Field F] (a b c : Fin (2 ^ 4)) :
    ExteriorAlgebras.tensor 4 F a b c = (ExteriorAlgebras.tensor 4 ℤ a b c : F) := by
  simp only [ExteriorAlgebras.tensor]
  split_ifs <;> simp

/-- Over every field, the structure tensor of `Λ(F^4)` has tensor rank at most `56`. -/
theorem rank_le (F : Type) [Field F] : tensorRank (ExteriorAlgebras.tensor 4 F) ≤ 56 := by
  have h := StructuredMatMul.tensorRank_le_of_check (ExteriorAlgebras.tensor 4 ℤ) 1 terms checked F
    (by simp)
  have e : (fun i j o => ((ExteriorAlgebras.tensor 4 ℤ i j o : ℤ) : F)) =
      ExteriorAlgebras.tensor 4 F := by
    funext a b c
    exact (tensor_cast F a b c).symm
  rwa [e, length_terms] at h

theorem main  :
    OpenTanuki.bilinearRank (Catalogue.exteriorProduct 4 ℂ) ≤ 81 := by
  exact (Phase1.algebraRank_structAlg _).trans_le ((rank_le ℂ).trans (by norm_num))

end ExteriorAlgebras.R003525