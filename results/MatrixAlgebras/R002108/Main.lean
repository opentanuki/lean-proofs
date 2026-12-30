import Catalogue.MatrixAlgebras
import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Catalogue.StructuredMatMul

/-! A decomposition of the tensor `⟨3, 4, 4⟩` into 38 products of linear forms, with integer coefficients, bounds the tensor rank of 3 × 4 by 4 × 4 matrix multiplication by 38. -/

namespace MatrixAlgebras.R002108
open OpenTanuki Catalogue SparseDecomposition

def termsPart0 : List (Term 12 16 12 ℤ) := [
  ⟨[(1, 1)], [(4, 1), (7, 1), (8, -1)], [(0, 1), (1, -1), (4, 1)]⟩,
  ⟨[(1, 1), (6, 1)], [(6, -1), (8, -1)], [(2, -1), (4, -1)]⟩,
  ⟨[(5, 1), (6, 1), (9, -1)], [(6, -1), (9, 1), (10, 1), (11, 1)], [(5, 1), (10, 1)]⟩,
  ⟨[(1, 1), (5, -1), (7, 1)], [(7, -1), (12, 1)], [(0, 1), (3, -1), (4, 1)]⟩,
  ⟨[(0, -1)], [(0, -1), (3, -1), (8, 1)], [(0, 1), (2, 1), (8, 1)]⟩,
  ⟨[(0, -1), (10, -1)], [(1, 1), (8, 1)], [(1, -1), (8, -1)]⟩,
  ⟨[(0, -1), (8, 1), (11, 1)], [(3, -1), (12, -1)], [(0, -1), (3, 1), (8, -1)]⟩,
  ⟨[(10, -1)], [(1, 1), (9, -1), (11, -1)], [(1, 1), (9, 1), (10, -1)]⟩,
  ⟨[(6, -1)], [(6, -1), (10, 1), (11, 1)], [(2, -1), (5, 1), (6, -1)]⟩,
  ⟨[(9, -1)], [(0, -1), (1, -1), (4, 1), (5, 1), (7, 1), (12, 1)], [(5, -1), (9, -1)]⟩,
  ⟨[(11, 1)], [(3, -1), (13, 1), (15, 1)], [(11, 1)]⟩,
  ⟨[(8, -1), (11, -1)], [(3, -1)], [(0, -1), (3, 1), (6, -1), (7, 1), (8, -1), (10, -1), (11, 1)]⟩,
  ⟨[(5, 1), (7, -1), (9, -1)], [(7, -1), (13, 1)], [(5, -1), (9, -1), (11, 1)]⟩,
  ⟨[(3, -1)], [(11, 1), (12, 1), (15, 1)], [(3, -1)]⟩,
  ⟨[(0, -1), (8, 1), (9, 1)], [(0, -1), (1, -1), (12, 1)], [(8, -1)]⟩,
  ⟨[(4, 1), (8, -1), (11, -1)], [(3, -1), (14, -1)], [(6, 1), (7, -1), (10, 1)]⟩,
  ⟨[(4, 1), (8, -1)], [(1, 1), (2, 1), (14, -1)], [(10, -1)]⟩,
  ⟨[(2, -1), (3, 1), (10, 1)], [(11, 1), (13, -1)], [(1, -1), (9, -1), (11, 1)]⟩,
  ⟨[(0, -1), (1, -1), (2, -1)], [(8, -1)], [(0, 1), (1, -1), (2, -1)]⟩,
  ⟨[(2, -1), (3, 1), (6, 1)], [(11, 1), (14, -1)], [(2, -1), (6, -1), (7, 1)]⟩,
  ⟨[(2, -1), (10, 1)], [(4, 1), (5, 1), (7, 1), (8, -1), (9, -1), (13, -1)], [(1, 1)]⟩,
  ⟨[(0, -2), (2, -1), (6, 1)], [(8, -1), (10, -1), (14, -1)], [(2, 1)]⟩,
  ⟨[(1, 1), (2, 1), (10, -1)], [(4, 1), (5, 1), (7, 1)], [(1, 1)]⟩,
  ⟨[(0, -1), (1, 1), (3, -1), (5, -1), (7, 1), (8, 1), (11, 1)], [(12, 1)], [(0, -1), (3, 1)]⟩,
  ⟨[(4, 1), (9, 1)], [(0, -1), (1, -1), (4, 1), (12, 1)], [(5, -1), (8, 1), (9, -1)]⟩,
  ⟨[(1, 1), (4, -1), (5, -1)], [(4, 1), (6, 1), (12, 1)], [(4, -1)]⟩,
  ⟨[(4, 1)], [(0, -1), (4, 1), (12, 1)], [(4, -1), (5, 1), (8, -1), (9, 1)]⟩,
  ⟨[(2, -1), (3, 1), (5, -1), (7, 1), (9, 1), (10, 1), (11, -1)], [(13, -1)], [(9, 1), (11, -1)]⟩,
  ⟨[(4, 1), (8, -1), (10, -1)], [(1, 1)], [(8, 1), (9, -1), (10, 1)]⟩,
  ⟨[(2, -1), (3, 1)], [(11, 1)], [(1, 1), (2, 1), (3, -1), (6, 1), (7, -1), (9, 1), (11, -1)]⟩,
  ⟨[(0, -1)], [(0, -1), (2, 1), (3, -1), (10, -2), (14, -2)], [(2, -1)]⟩,
  ⟨[(7, -1)], [(7, -1), (14, -1), (15, -1)], [(7, 1)]⟩,
  ⟨[(5, 1), (7, -1)], [(7, -1)], [(0, 1), (3, -1), (4, 1), (5, 1), (7, -1), (9, 1), (11, -1)]⟩,
  ⟨[(4, 1), (5, 1), (6, 1)], [(6, -1)], [(4, 1), (6, -1), (10, -1)]⟩,
  ⟨[(5, 1), (6, 1), (9, -1), (10, -1)], [(9, -1), (10, -1), (11, -1)], [(10, 1)]⟩,
  ⟨[(4, 1)], [(2, -1), (3, -1), (6, 1)], [(6, -1), (10, -1)]⟩,
  ⟨[(2, -1), (3, 1), (4, -1), (6, 1), (7, -1), (8, 1), (11, 1)], [(14, 1)], [(6, -1), (7, 1)]⟩,
  ⟨[(5, 1), (9, -1)], [(5, 1), (6, 1), (9, -1), (10, -1), (11, -1), (13, 1)], [(5, 1)]⟩
]

def terms : List (Term 12 16 12 ℤ) :=
  termsPart0

/-- `1` times the integer tensor `⟨3, 4, 4⟩`, listed slice by slice. -/
def target : Fin 12 → Slice 16 12 ℤ :=
  StructuredMatMul.denseSlices fun i j o => 1 * (Tensor.matMul 3 4 4 : Tensor _ _ _ ℤ) i j o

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

theorem length_terms : terms.length = 38 := by
  decide +kernel

theorem matMul_cast (S : Type) [CommRing S] :
    (fun i j o => ((Tensor.matMul 3 4 4 : Tensor _ _ _ ℤ) i j o : S)) = Tensor.matMul 3 4 4 := by
  funext i j o
  simp only [Tensor.matMul]
  split_ifs <;> simp

/-- Over every commutative ring, `⟨3, 4, 4⟩` has tensor rank at most `38`. -/
theorem rank_le (S : Type) [CommRing S] :
    tensorRank (Tensor.matMul 3 4 4 : Tensor _ _ _ S) ≤ 38 := by
  have h := StructuredMatMul.tensorRank_le_of_check (Tensor.matMul 3 4 4) 1 terms checked S
    (by simp)
  rwa [matMul_cast, length_terms] at h

theorem main (R : Type) [Field R] [CharZero R] :
    OpenTanuki.bilinearRank (Catalogue.matrixMultiplication R 3 4 4) ≤ 38 := by
  rw [matrixMultiplication, Phase1.bilinearRank_tensorBilin]
  exact (rank_le R)

end MatrixAlgebras.R002108