import Catalogue.MatrixAlgebras
import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Catalogue.StructuredMatMul

/-! A decomposition of `4` times the tensor `⟨4, 4, 4⟩` into 48 products of linear forms, with integer coefficients, bounds the tensor rank of 4 × 4 by 4 × 4 matrix multiplication by 48. -/

namespace MatrixAlgebras.R003945
open OpenTanuki Catalogue SparseDecomposition

def termsPart0 : List (Term 16 16 16 ℤ) := [
  ⟨[(0, -1), (4, 1), (8, 1)], [(0, -1), (1, -1), (2, 1)], [(8, -4), (9, -4), (10, -4)]⟩,
  ⟨[(10, 1), (14, 1)], [(1, 1), (2, -1), (3, -1), (5, 1), (6, -1), (7, -1), (9, -1), (10, 1), (11, 1)], [(2, -4), (6, -4), (14, 4)]⟩,
  ⟨[(12, -1), (14, -1), (15, 1)], [(9, 1)], [(9, 4), (10, 4), (11, 4), (13, -4), (14, -4), (15, -4)]⟩,
  ⟨[(0, -1), (1, 2), (2, 1), (12, -2), (13, 2), (15, 2)], [(5, 1), (12, 1)], [(0, -2), (1, 2), (3, 2), (12, 2), (14, 1), (15, -1)]⟩,
  ⟨[(5, -1), (6, -1), (7, 1)], [(7, -1), (11, 1), (15, 1)], [(7, 4), (11, -4), (15, 4)]⟩,
  ⟨[(5, 1), (9, 1)], [(0, -1), (1, 1), (3, -1), (4, -1), (5, 1), (7, -1), (8, 1), (9, -1), (11, 1)], [(0, -4), (4, -4), (12, 4)]⟩,
  ⟨[(0, -1), (1, 1), (2, 1), (12, -1), (13, 1), (14, 1)], [(8, 1)], [(8, -4), (10, -4), (11, 4), (12, 4), (14, 4), (15, -4)]⟩,
  ⟨[(4, -1), (6, -1), (7, 1)], [(3, 1), (11, 1), (15, 1)], [(1, -4), (2, -4), (3, -4), (5, -4), (6, -4), (7, -4)]⟩,
  ⟨[(2, -2), (6, 2), (9, -1), (11, 1)], [(6, -1), (8, 1), (9, 1), (14, 1)], [(4, 1), (5, 1), (10, 2), (14, -2)]⟩,
  ⟨[(11, 1), (15, 1)], [(1, -1), (2, 1), (3, 1), (5, -1), (6, 1), (7, 1), (13, -1), (14, 1), (15, 1)], [(5, 4), (9, -4)]⟩,
  ⟨[(4, -1), (5, 1), (6, 1)], [(3, -1), (7, -1), (11, 1)], [(0, -4), (2, -4), (3, 4), (4, -4), (6, -4), (7, 4), (12, 4), (14, 4), (15, -4)]⟩,
  ⟨[(0, -1), (2, -1), (7, 2), (11, 2)], [(0, 1), (1, -1), (3, 1), (8, 1), (9, -1), (11, 1), (12, 2), (14, -1), (15, 1)], [(1, 2), (4, 1), (5, 1)]⟩,
  ⟨[(15, 1)], [(5, -1), (9, 1), (13, 1)], [(5, 4), (9, -4), (13, 4)]⟩,
  ⟨[(12, -1), (13, 1), (15, 1)], [(5, 1)], [(0, 4), (1, -4), (3, -4), (12, -4), (13, 4), (15, 4)]⟩,
  ⟨[(9, -1), (10, -2), (11, 1), (12, -2), (14, -2), (15, 2)], [(1, 1), (2, -1), (3, -1), (9, 1)], [(9, -2), (10, -2), (11, -2), (14, 1), (15, 1)]⟩,
  ⟨[(7, 1), (11, 1)], [(0, 1), (1, -1), (3, 1), (8, 1), (9, -1), (11, 1), (12, 1), (13, -1), (15, 1)], [(1, -4), (5, -4)]⟩,
  ⟨[(0, 1), (1, -2), (2, -1), (9, -2), (10, -2), (11, 2), (13, -2), (14, -2), (15, 2)], [(5, -1), (6, 1), (7, 1), (12, 1), (14, -1), (15, 1)], [(3, -2), (14, -1), (15, 1)]⟩,
  ⟨[(1, -1), (5, 1), (9, 1)], [(4, -1), (5, -1), (6, 1)], [(0, 4), (12, -4)]⟩,
  ⟨[(0, -1), (2, 1), (5, 2), (9, 2)], [(0, -1), (1, 1), (3, -1), (5, 2), (6, -1), (7, -1), (8, 1), (9, -1), (11, 1)], [(0, 2), (4, 1), (5, 1), (12, -2)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1), (4, -1), (5, 1), (6, 1)], [(6, 1)], [(0, -4), (2, -4), (3, 4), (12, 4), (14, 4), (15, -4)]⟩,
  ⟨[(12, 1)], [(1, -1), (5, -1), (9, 1)], [(0, 4), (1, 4), (2, 4), (4, 4), (5, 4), (6, 4), (12, -4), (13, -4), (14, -4)]⟩,
  ⟨[(0, 1), (2, 1), (4, -2), (6, -2), (7, 2)], [(3, 1), (11, 1), (14, 1), (15, 1)], [(1, 2), (2, 2), (3, 2), (4, 1), (5, 1), (6, 2)]⟩,
  ⟨[(1, 1), (13, 1)], [(4, -1), (8, 1), (12, 1)], [(4, -4), (8, 4), (12, -4)]⟩,
  ⟨[(2, -1), (6, 1)], [(6, -1), (10, 1), (14, 1)], [(6, 4), (10, -4), (14, 4)]⟩,
  ⟨[(5, -2), (6, -2), (7, 2), (9, -1), (11, 1)], [(7, -1), (8, 1), (9, -1), (11, 2), (15, 1)], [(4, -1), (5, 1), (11, 2), (15, -2)]⟩,
  ⟨[(0, -1), (4, 1)], [(2, 1), (6, 1), (14, 1)], [(4, 4), (5, 4), (6, 4), (8, -4), (9, -4), (10, -4)]⟩,
  ⟨[(1, -1), (2, -1), (3, 1), (9, -1), (10, -1), (11, 1), (13, -1), (14, -1), (15, 1)], [(12, 1), (14, -1), (15, 1)], [(3, 4)]⟩,
  ⟨[(0, -2), (4, 2), (9, 1), (11, 1)], [(0, -1), (1, -1), (2, 2), (6, 1), (14, 1)], [(4, -1), (5, -1), (8, 2), (9, 2), (10, 2)]⟩,
  ⟨[(2, -1), (6, 1), (10, 1)], [(8, -1), (9, -1), (10, 1)], [(10, 4), (14, -4)]⟩,
  ⟨[(0, -1), (1, 1), (3, 1), (12, -1), (13, 1), (15, 1)], [(12, 1)], [(0, 4), (1, -4), (3, -4)]⟩,
  ⟨[(2, 1), (10, 1), (14, 1)], [(0, 1), (2, -1), (3, 1), (8, 1), (10, -1), (11, 1), (12, 1), (14, -1), (15, 1)], [(2, -4), (6, -4)]⟩,
  ⟨[(0, 1), (2, -1), (4, -2), (5, 2), (6, 2)], [(3, -1), (6, 1), (7, -1), (11, 1)], [(0, 2), (2, 2), (3, -2), (4, 1), (5, 1), (6, 2), (12, -2), (14, -2), (15, 2)]⟩,
  ⟨[(5, -1), (6, -1), (7, 1), (9, -1), (10, -1), (11, 1)], [(8, 1), (9, -1), (11, 1)], [(11, -4), (15, 4)]⟩,
  ⟨[(0, -1), (2, 1), (12, -2)], [(0, 1), (1, -1), (5, -1), (8, 1), (9, 1), (12, 1)], [(0, 2), (1, 2), (2, 2), (4, 2), (5, 2), (6, 2), (12, -2), (14, -1), (15, 1)]⟩,
  ⟨[(4, -2), (5, 2), (7, 2), (9, 1), (11, 1)], [(0, -1), (1, 1), (7, 1), (15, 1)], [(4, 1), (5, -1), (8, -2), (9, 2), (11, 2)]⟩,
  ⟨[(0, 1), (2, 1), (3, -1), (4, -1), (6, -1), (7, 1)], [(14, 1)], [(1, -4), (2, -4), (3, -4)]⟩,
  ⟨[(1, 1), (9, 1), (13, 1)], [(0, 1), (2, -1), (3, 1), (4, 1), (6, -1), (7, 1), (12, 1), (14, -1), (15, 1)], [(4, -4), (8, 4)]⟩,
  ⟨[(1, -2), (9, -1), (11, 1), (13, -2)], [(0, 1), (2, -1), (3, 1), (6, -1), (7, 1), (8, 1), (12, 2), (14, -1), (15, 1)], [(4, -2), (8, 2), (14, 1), (15, -1)]⟩,
  ⟨[(0, -1), (1, 1), (2, 1), (8, -1), (9, 1), (10, 1), (12, -1), (13, 1), (14, 1)], [(0, 1), (2, -1), (3, 1)], [(8, 4), (10, 4), (11, -4)]⟩,
  ⟨[(0, -1), (2, 1), (10, 2), (14, 2)], [(0, 1), (1, 1), (2, -2), (5, 1), (6, -1), (7, -1), (8, 1), (9, -1), (11, 2), (12, 1), (14, -1), (15, 1)], [(2, 2), (6, 2), (14, -1), (15, 1)]⟩
]

def termsPart1 : List (Term 16 16 16 ℤ) := [
  ⟨[(3, -1), (7, 1), (11, 1)], [(12, -1), (13, -1), (14, 1)], [(1, 4)]⟩,
  ⟨[(0, 1), (12, 1)], [(0, 1), (8, 1), (12, 1)], [(0, 4), (1, 4), (2, 4), (4, 4), (5, 4), (6, 4)]⟩,
  ⟨[(8, -1), (10, -1), (11, 1), (12, -1), (14, -1), (15, 1)], [(1, -1), (2, 1), (3, 1)], [(9, -4), (10, -4), (11, -4)]⟩,
  ⟨[(9, -1), (11, 1), (15, 2)], [(1, -1), (2, 1), (3, 1), (5, -2), (6, 1), (7, 1), (9, 1), (14, 1), (15, 1)], [(5, -2), (9, 2), (14, 1), (15, 1)]⟩,
  ⟨[(4, -1), (5, 1), (7, 1), (8, -1), (9, 1), (11, 1)], [(0, 1), (1, -1), (3, 1)], [(8, -4), (9, 4), (11, 4)]⟩,
  ⟨[(4, -1), (5, 1), (7, 1)], [(3, 1), (7, 1), (15, 1)], [(4, -4), (5, 4), (7, 4), (8, 4), (9, -4), (11, -4)]⟩,
  ⟨[(9, -1), (10, -1), (11, 1), (13, -1), (14, -1), (15, 1)], [(5, -1), (6, 1), (7, 1)], [(3, 4), (15, -4)]⟩,
  ⟨[(0, 2), (1, -2), (2, -2), (9, -1), (10, -2), (11, 1), (12, 2), (13, -2), (14, -2)], [(0, -1), (2, 1), (3, -1), (8, 1)], [(8, -2), (10, -2), (11, 2), (14, 1), (15, -1)]⟩
]

def terms : List (Term 16 16 16 ℤ) :=
  termsPart0 ++ termsPart1

/-- `4` times the integer tensor `⟨4, 4, 4⟩`, listed slice by slice. -/
def target : Fin 16 → Slice 16 16 ℤ :=
  StructuredMatMul.denseSlices fun i j o => 4 * (Tensor.matMul 4 4 4 : Tensor _ _ _ ℤ) i j o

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

theorem length_terms : terms.length = 48 := by
  decide +kernel

theorem matMul_cast (S : Type) [CommRing S] :
    (fun i j o => ((Tensor.matMul 4 4 4 : Tensor _ _ _ ℤ) i j o : S)) = Tensor.matMul 4 4 4 := by
  funext i j o
  simp only [Tensor.matMul]
  split_ifs <;> simp

/-- Over every commutative ring in which `4` is a unit, `⟨4, 4, 4⟩` has tensor rank at
most `48`. -/
theorem rank_le (S : Type) [CommRing S] (hD : IsUnit ((4 : ℤ) : S)) :
    tensorRank (Tensor.matMul 4 4 4 : Tensor _ _ _ S) ≤ 48 := by
  have h := StructuredMatMul.tensorRank_le_of_check (Tensor.matMul 4 4 4) 4 terms checked S hD
  rwa [matMul_cast, length_terms] at h

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 3) :
    OpenTanuki.bilinearRank (Catalogue.matrixMultiplication R 4 4 4) ≤ 48 := by
  rw [matrixMultiplication, Phase1.bilinearRank_tensorBilin]
  have h3 : ((3 : ℕ) : R) = 0 := hcard ▸ Nat.cast_card_eq_zero R
  have h2 : (2 : R) ≠ 0 := by
    intro h
    apply one_ne_zero (α := R)
    push_cast at h3
    linear_combination h3 - h
  exact (rank_le R (by rw [show ((4 : ℤ) : R) = 2 ^ 2 by norm_num]; exact (isUnit_iff_ne_zero.mpr h2).pow 2))

end MatrixAlgebras.R003945