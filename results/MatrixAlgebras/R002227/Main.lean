import Catalogue.MatrixAlgebras
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Catalogue.StructuredMatMul

/-! A decomposition of the tensor `⟨3, 5, 5⟩` into 58 products of linear forms, with integer coefficients, bounds the tensor rank, and so the border rank, of 3 × 5 by 5 × 5 matrix multiplication by 58. -/

namespace MatrixAlgebras.R002227
open OpenTanuki Catalogue SparseDecomposition

def termsPart0 : List (Term 15 25 15 ℤ) := [
  ⟨[(8, 1)], [(2, 1), (6, 1), (7, 1), (8, -1), (12, 1), (14, -1), (17, -1), (18, 1), (19, 1)], [(3, 1), (8, 1)]⟩,
  ⟨[(3, -1), (8, 1)], [(3, 1), (11, -1), (13, 1), (15, 1), (16, 1), (18, -1), (20, 1), (23, -1), (24, -1)], [(3, 1)]⟩,
  ⟨[(1, 1), (6, -1), (9, -1)], [(6, 1), (8, -1)], [(5, 1), (7, 1), (8, 1)]⟩,
  ⟨[(1, 1), (3, 1), (4, -1)], [(15, 1)], [(0, 1), (2, 1), (5, 1)]⟩,
  ⟨[(1, 1), (6, -1), (7, 1)], [(6, 1), (10, 1)], [(0, 1), (1, 1), (3, 1), (5, 1)]⟩,
  ⟨[(6, -1), (7, 1), (11, 1)], [(6, 1), (12, -1)], [(7, -1), (11, 1), (12, -1), (13, 1)]⟩,
  ⟨[(4, 1), (12, 1), (14, 1)], [(10, -1), (21, 1)], [(0, 1), (1, 1), (3, 1), (10, -1)]⟩,
  ⟨[(2, 1), (3, 1), (13, 1)], [(12, 1), (14, 1), (16, 1)], [(2, 1), (11, 1), (12, -1), (13, 1)]⟩,
  ⟨[(9, 1), (10, -1), (14, -1)], [(3, 1), (24, 1)], [(8, -1), (9, 1), (13, -1)]⟩,
  ⟨[(0, -1), (3, -1), (8, 1)], [(3, 1), (14, -1), (19, 1)], [(3, -1), (8, -1), (9, 1)]⟩,
  ⟨[(1, 1), (5, 1), (6, -1)], [(0, 1), (9, 1)], [(0, 1), (4, 1), (5, 1)]⟩,
  ⟨[(5, 1), (6, -1), (11, 1)], [(2, 1), (9, -1)], [(7, 1), (12, 1), (14, -1)]⟩,
  ⟨[(4, 1), (10, 1), (14, 1)], [(0, -1), (24, 1)], [(0, 1), (4, 1), (10, -1)]⟩,
  ⟨[(1, 1), (8, 1)], [(2, -1), (6, -1), (7, -1), (8, 1), (12, -1), (17, 1)], [(3, 1), (7, 1), (8, 1)]⟩,
  ⟨[(0, 1), (3, 1), (13, 1)], [(2, 1), (14, -1), (19, 1)], [(2, 1), (12, -1), (14, 1)]⟩,
  ⟨[(2, 1), (3, 1), (5, -1), (7, -1), (8, -1)], [(1, 1), (14, 1)], [(1, -1), (4, 1), (6, -1)]⟩,
  ⟨[(3, -1), (4, 1), (8, 1)], [(15, -1), (20, -1), (23, 1), (24, 1)], [(3, 1), (5, -1)]⟩,
  ⟨[(4, 1), (13, 1)], [(15, 1), (22, 1)], [(2, 1), (10, 1)]⟩,
  ⟨[(9, 1), (11, 1)], [(6, 1), (8, -1), (22, 1)], [(7, 1), (13, -1)]⟩,
  ⟨[(9, -1), (12, 1), (14, 1)], [(1, 1), (11, -1), (13, 1), (21, 1)], [(6, -1), (13, 1)]⟩,
  ⟨[(2, 1), (3, 1), (8, -1)], [(11, -1), (13, 1), (16, 1)], [(3, 1), (6, -1)]⟩,
  ⟨[(2, 1), (3, 1), (7, -1), (8, -1), (9, -1), (12, 1), (14, 1)], [(1, 1), (11, -1), (13, 1)], [(6, 1)]⟩,
  ⟨[(2, -1), (3, -1)], [(14, 1), (16, 1)], [(1, -1), (2, 1), (6, -1), (11, 1), (12, -1), (13, 1)]⟩,
  ⟨[(1, -1), (2, 1), (4, 1), (6, 1), (7, -1), (12, 1), (14, 1)], [(10, 1)], [(0, 1), (1, 1), (3, 1)]⟩,
  ⟨[(2, -1), (3, -1), (6, -1), (7, 1), (11, 1), (12, -1), (13, -1)], [(12, 1)], [(11, 1), (12, -1), (13, 1)]⟩,
  ⟨[(0, 1), (3, 1), (5, -1), (8, -1), (9, -1), (10, 1), (14, 1)], [(3, 1)], [(8, -1), (9, 1)]⟩,
  ⟨[(0, 1), (1, -1), (4, 1), (5, -1), (6, 1), (10, 1), (14, 1)], [(0, 1)], [(0, 1), (4, 1)]⟩,
  ⟨[(0, -1), (3, -1), (5, 1), (6, -1), (10, -1), (11, 1), (13, -1)], [(2, 1)], [(12, -1), (14, 1)]⟩,
  ⟨[(6, 1), (7, -1)], [(6, 1)], [(0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (7, -1), (8, 1), (11, 1), (12, -1), (13, 1)]⟩,
  ⟨[(10, -1), (14, -1)], [(24, 1)], [(0, 1), (4, 1), (8, 1), (9, -1), (10, -1), (13, 1), (14, -1)]⟩,
  ⟨[(0, 1), (3, 1)], [(14, 1), (19, -1)], [(2, 1), (3, 1), (4, -1), (8, 1), (9, -1), (12, -1), (14, 1)]⟩,
  ⟨[(5, -1), (6, 1)], [(9, 1)], [(0, 1), (4, 1), (5, 1), (7, -1), (9, 1), (12, -1), (14, 1)]⟩,
  ⟨[(12, -1), (14, -1)], [(21, 1)], [(0, 1), (1, 1), (3, 1), (6, -1), (10, -1), (11, -1)]⟩,
  ⟨[(6, 1), (8, 1), (11, -1)], [(2, 1), (6, 1), (7, 1), (8, -1), (12, 1)], [(7, 1)]⟩,
  ⟨[(1, -1), (3, -1), (13, -1)], [(2, 1), (12, 1), (15, 1), (17, -1)], [(2, 1)]⟩,
  ⟨[(4, 1)], [(15, 1), (20, 1), (21, -1), (24, -1)], [(0, 1), (3, 1), (10, -1)]⟩,
  ⟨[(9, 1)], [(6, 1), (8, -1), (23, 1), (24, 1)], [(5, 1), (8, 1), (13, 1)]⟩,
  ⟨[(9, 1), (14, -1)], [(1, 1), (3, 1), (11, -1), (13, 1), (21, 1), (22, 1), (23, -1)], [(13, 1)]⟩,
  ⟨[(11, 1)], [(5, 1), (22, -1)], [(10, 1)]⟩,
  ⟨[(1, -1)], [(5, -1), (6, 1), (9, 1), (15, 1)], [(0, 1), (5, 1)]⟩
]

def termsPart1 : List (Term 15 25 15 ℤ) := [
  ⟨[(11, 1)], [(6, 1), (7, 1), (9, 1), (22, -1)], [(7, 1), (12, 1)]⟩,
  ⟨[(13, 1)], [(16, 1), (17, 1), (19, 1), (22, 1)], [(2, -1), (12, 1)]⟩,
  ⟨[(2, 1)], [(10, -1), (11, 1), (16, -1)], [(1, 1), (3, 1)]⟩,
  ⟨[(12, 1)], [(1, -1), (11, 1), (12, 1), (14, 1), (21, -1)], [(11, 1), (13, 1)]⟩,
  ⟨[(7, 1)], [(6, 1), (13, 1)], [(6, 1), (8, 1)]⟩,
  ⟨[(10, 1)], [(2, 1), (4, 1), (24, -1)], [(14, 1)]⟩,
  ⟨[(5, 1)], [(3, 1), (4, 1), (9, 1), (14, -1)], [(9, 1)]⟩,
  ⟨[(0, 1)], [(0, -1), (1, 1), (4, 1), (14, 1), (19, -1)], [(4, 1)]⟩,
  ⟨[(13, 1)], [(16, -1), (18, 1), (22, 1)], [(13, 1)]⟩,
  ⟨[(4, -1), (14, -1)], [(0, 1), (10, 1), (20, -1), (22, 1)], [(10, 1)]⟩,
  ⟨[(1, -1), (6, 1)], [(0, 1), (5, 1), (6, 1), (8, -1), (10, 1)], [(5, 1)]⟩,
  ⟨[(10, 1), (12, 1)], [(1, 1)], [(11, 1)]⟩,
  ⟨[(0, -1), (2, -1), (3, -1), (5, 1), (7, 1), (8, 1)], [(1, 1)], [(1, -1), (4, 1)]⟩,
  ⟨[(5, 1), (7, 1), (8, 1)], [(14, 1)], [(1, -1), (4, 1), (6, -1), (9, 1)]⟩,
  ⟨[(12, 1), (13, 1)], [(14, 1)], [(11, -1), (13, -1), (14, 1)]⟩,
  ⟨[(1, 1)], [(2, 1), (7, 1), (12, 1), (17, -1)], [(2, 1), (3, 1), (7, 1), (8, 1)]⟩,
  ⟨[(3, -1), (4, 1), (8, 1), (9, -1)], [(20, -1), (23, 1), (24, 1)], [(5, 1)]⟩,
  ⟨[(11, 1), (13, -1), (14, 1)], [(22, 1)], [(10, 1), (12, 1), (13, 1)]⟩
]

def terms : List (Term 15 25 15 ℤ) :=
  termsPart0 ++ termsPart1

/-- `1` times the integer tensor `⟨3, 5, 5⟩`, listed slice by slice. -/
def target : Fin 15 → Slice 25 15 ℤ :=
  StructuredMatMul.denseSlices fun i j o => 1 * (Tensor.matMul 3 5 5 : Tensor _ _ _ ℤ) i j o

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

theorem length_terms : terms.length = 58 := by
  decide +kernel

theorem matMul_cast (S : Type) [CommRing S] :
    (fun i j o => ((Tensor.matMul 3 5 5 : Tensor _ _ _ ℤ) i j o : S)) = Tensor.matMul 3 5 5 := by
  funext i j o
  simp only [Tensor.matMul]
  split_ifs <;> simp

/-- Over every commutative ring, `⟨3, 5, 5⟩` has tensor rank at most `58`. -/
theorem rank_le (S : Type) [CommRing S] :
    tensorRank (Tensor.matMul 3 5 5 : Tensor _ _ _ S) ≤ 58 := by
  have h := StructuredMatMul.tensorRank_le_of_check (Tensor.matMul 3 5 5) 1 terms checked S
    (by simp)
  rwa [matMul_cast, length_terms] at h

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 3) :
    OpenTanuki.bilinearBorderRank (Catalogue.matrixMultiplication R 3 5 5) ≤ 60 := by
  have _hcard := hcard

  rw [bilinearBorderRank_of_eval _ _ fun _ _ => rfl]
  exact (borderRank_le_tensorRank _).trans ((rank_le R).trans (by norm_num))

end MatrixAlgebras.R002227