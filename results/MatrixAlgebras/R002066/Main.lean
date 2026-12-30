import Catalogue.MatrixAlgebras
import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Catalogue.StructuredMatMul

/-! A decomposition of the tensor `⟨3, 3, 5⟩` into 36 products of linear forms, with integer coefficients, bounds the tensor rank of 3 × 3 by 3 × 5 matrix multiplication by 36. -/

namespace MatrixAlgebras.R002066
open OpenTanuki Catalogue SparseDecomposition

def termsPart0 : List (Term 9 15 15 ℤ) := [
  ⟨[(8, 1)], [(10, 1)], [(10, 1), (14, -1)]⟩,
  ⟨[(2, 1), (5, 1)], [(4, 1), (9, -1), (14, -1)], [(5, 1), (9, -1)]⟩,
  ⟨[(2, 1), (4, -1), (5, 1)], [(4, 1), (9, -1), (10, -1), (14, -1)], [(4, -1), (5, -1), (9, 1)]⟩,
  ⟨[(0, 1), (2, 1), (4, -1), (5, 1)], [(4, 1), (8, 1)], [(4, 1), (8, -1)]⟩,
  ⟨[(3, 1), (4, 1), (6, -1)], [(4, 1), (5, -1), (9, -1), (10, -1), (14, -1)], [(5, -1), (14, -1)]⟩,
  ⟨[(3, 1), (6, -1)], [(0, 1), (4, 1), (5, -1), (9, -1), (10, -1), (14, -1)], [(5, 1)]⟩,
  ⟨[(4, 1), (5, -1)], [(10, 1), (14, 1)], [(4, 1), (6, 1), (9, -1)]⟩,
  ⟨[(3, 1), (4, 1), (6, -1), (8, -1)], [(6, 1), (7, 1), (10, -1), (14, -1)], [(6, 1), (14, 1)]⟩,
  ⟨[(2, 1)], [(10, 1)], [(0, 1), (4, -1), (5, -1), (9, 1)]⟩,
  ⟨[(3, 1), (4, 1), (6, -1), (7, -1)], [(5, 1), (6, 1), (7, 1), (9, 1)], [(14, -1)]⟩,
  ⟨[(1, 1), (2, -1), (4, 1), (5, -1)], [(8, 1), (9, 1)], [(4, 1)]⟩,
  ⟨[(0, 1), (1, 1)], [(8, 1)], [(3, 1), (4, -1), (13, -1)]⟩,
  ⟨[(3, 1), (4, 1)], [(4, 1)], [(8, -1), (9, 1), (14, 1)]⟩,
  ⟨[(0, 1), (2, 1), (3, 1), (5, 1)], [(2, 1), (3, 1), (4, 1)], [(8, 1)]⟩,
  ⟨[(0, 1), (1, 1), (7, 1)], [(0, 1), (3, 1), (8, -1), (13, -1)], [(0, 1), (13, -1)]⟩,
  ⟨[(0, 1)], [(3, 1), (8, -1), (13, -1)], [(0, -1), (2, -1), (3, 1)]⟩,
  ⟨[(0, 1), (1, 1), (7, 1), (8, -1)], [(1, 1), (13, 1)], [(1, 1), (13, -1)]⟩,
  ⟨[(7, 1)], [(5, 1)], [(0, -1), (10, 1), (14, -1)]⟩,
  ⟨[(6, 1)], [(0, 1)], [(5, 1), (10, 1), (13, -1)]⟩,
  ⟨[(7, 1), (8, -1)], [(6, 1), (7, 1)], [(1, -1), (11, 1), (14, -1)]⟩,
  ⟨[(3, 1), (6, -1), (8, -1)], [(1, 1), (6, -1), (7, -1), (11, -1), (12, -1)], [(6, 1), (12, 1)]⟩,
  ⟨[(0, 1), (2, 1), (5, 1)], [(2, 1), (3, 1), (8, -1), (13, -1)], [(2, 1), (8, -1)]⟩,
  ⟨[(1, 1), (7, 1), (8, -1)], [(1, 1), (6, -1), (7, -1), (11, -1)], [(1, -1), (11, 1), (12, -1)]⟩,
  ⟨[(1, 1), (7, 1)], [(0, 2), (1, -1), (3, 2), (5, -2), (6, 1), (8, -2), (11, 1), (13, -2)], [(11, 1), (12, -1)]⟩,
  ⟨[(3, 1), (6, -1)], [(1, 1), (2, 1), (6, -1), (7, -1), (11, -1), (12, -1)], [(12, -1)]⟩,
  ⟨[(0, 1), (1, 1), (6, 1), (7, 1)], [(0, 1), (1, 1), (3, 1)], [(13, 1)]⟩,
  ⟨[(6, 1), (8, 1)], [(1, 1)], [(6, 1), (11, 1), (13, -1)]⟩,
  ⟨[(3, 1), (5, 1), (6, -1), (8, -1)], [(10, 1), (11, 1), (12, 1), (14, 1)], [(6, 1)]⟩,
  ⟨[(3, 1)], [(2, 1)], [(7, 1), (8, -1), (12, 1)]⟩,
  ⟨[(1, 1), (7, 1)], [(0, 1), (3, 1), (5, -1), (8, -1), (13, -1)], [(0, -1), (11, -2), (12, 2)]⟩,
  ⟨[(2, 1), (5, 1)], [(2, 1), (3, 1), (8, -1), (12, -1), (13, -1)], [(2, -1)]⟩,
  ⟨[(5, 1)], [(12, 1)], [(2, -1), (6, -1), (7, 1)]⟩,
  ⟨[(1, 1), (2, -1), (7, 1), (8, -1)], [(11, 1), (13, 1)], [(1, -1)]⟩,
  ⟨[(0, 1), (2, 1)], [(13, 1)], [(1, -1), (3, 1), (8, -1)]⟩,
  ⟨[(1, 1)], [(7, 1)], [(1, -1), (2, 1), (11, 1), (12, -1)]⟩,
  ⟨[(4, 1)], [(7, 1)], [(6, -1), (7, 1)]⟩
]

def terms : List (Term 9 15 15 ℤ) :=
  termsPart0

/-- `1` times the integer tensor `⟨3, 3, 5⟩`, listed slice by slice. -/
def target : Fin 9 → Slice 15 15 ℤ :=
  StructuredMatMul.denseSlices fun i j o => 1 * (Tensor.matMul 3 3 5 : Tensor _ _ _ ℤ) i j o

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

theorem length_terms : terms.length = 36 := by
  decide +kernel

theorem matMul_cast (S : Type) [CommRing S] :
    (fun i j o => ((Tensor.matMul 3 3 5 : Tensor _ _ _ ℤ) i j o : S)) = Tensor.matMul 3 3 5 := by
  funext i j o
  simp only [Tensor.matMul]
  split_ifs <;> simp

/-- Over every commutative ring, `⟨3, 3, 5⟩` has tensor rank at most `36`. -/
theorem rank_le (S : Type) [CommRing S] :
    tensorRank (Tensor.matMul 3 3 5 : Tensor _ _ _ S) ≤ 36 := by
  have h := StructuredMatMul.tensorRank_le_of_check (Tensor.matMul 3 3 5) 1 terms checked S
    (by simp)
  rwa [matMul_cast, length_terms] at h

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 3) :
    OpenTanuki.bilinearRank (Catalogue.matrixMultiplication R 3 3 5) ≤ 38 := by
  rw [matrixMultiplication, Phase1.bilinearRank_tensorBilin]
  have _hcard := hcard
  exact (rank_le R).trans (by norm_num)

end MatrixAlgebras.R002066