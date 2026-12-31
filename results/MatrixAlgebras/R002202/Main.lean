import Catalogue.MatrixAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Catalogue.StructuredMatMul
import OpenTanuki.Catalogue.MatMulCycle

/-! A decomposition of `2` times the tensor `⟨7, 3, 4⟩` into 63 products of linear forms, with integer coefficients, bounds the tensor rank of that tensor by 63; cyclic symmetry carries the bound to the cyclically permuted product, and border rank is at most tensor rank. -/

namespace MatrixAlgebras.R002202
open OpenTanuki Catalogue SparseDecomposition

def termsPart0 : List (Term 21 12 28 ℤ) := [
  ⟨[(1, 1), (4, -1), (10, 1), (16, 1), (19, 1)], [(4, 1), (7, 1)], [(24, 1), (26, -1), (27, 1)]⟩,
  ⟨[(3, -1), (15, 1), (18, 1)], [(0, 1), (1, 1), (4, -1), (5, -1)], [(4, -1), (5, -1), (6, 1), (7, 1), (12, -2), (16, 2), (24, 2)]⟩,
  ⟨[(2, 1), (11, 1), (20, 1)], [(5, -1), (7, 1), (9, 1), (11, -1)], [(0, 1), (1, 1), (2, 1), (3, -1), (11, 2), (23, 2), (27, -2)]⟩,
  ⟨[(3, 1), (12, 1), (18, -1)], [(0, 1), (2, 1)], [(6, 2), (16, 2), (24, 1), (26, 1), (27, -1)]⟩,
  ⟨[(11, 1)], [(1, -1), (3, 1), (9, -1), (11, 1)], [(0, 1), (1, 1), (2, 1), (3, -1), (11, 2), (12, 1), (13, -1), (14, 1), (15, 1), (23, 2), (27, -2)]⟩,
  ⟨[(2, 1), (17, 1), (20, 1)], [(8, 1), (11, 1)], [(0, 2), (23, 2), (24, -1), (26, 1), (27, -1)]⟩,
  ⟨[(15, -1), (16, 1), (17, 1)], [(8, 1), (9, 1)], [(20, 2), (22, -2), (23, -2)]⟩,
  ⟨[(16, 1)], [(4, 1), (5, 1), (8, -1), (9, -1)], [(20, 1), (21, 1), (22, 1), (23, 1), (24, -2)]⟩,
  ⟨[(1, 1), (2, 1), (11, 1), (20, 1)], [(5, 1), (7, -1), (9, 1), (11, 1)], [(0, 1), (1, 1), (2, 1), (3, -1)]⟩,
  ⟨[(0, 1), (14, 1)], [(1, 1), (2, -1), (9, 1), (11, 1)], [(2, -2), (19, 2), (24, -1), (26, 1), (27, 1)]⟩,
  ⟨[(6, 1), (7, -1), (8, -1)], [(9, 1), (10, 1)], [(8, 2), (10, -2), (11, 2)]⟩,
  ⟨[(8, 1), (14, -1), (20, 1)], [(5, -1), (6, 1), (9, 1), (10, -1)], [(2, 2), (8, 1), (9, 1), (10, -1), (11, 1), (22, 2), (26, -2)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1)], [(9, 1), (11, 1)], [(0, 2), (2, 2), (3, -2)]⟩,
  ⟨[(3, -1), (13, 1), (15, 1), (18, 1)], [(1, -1), (2, 1), (4, 1), (5, 1)], [(16, 2), (24, 1), (26, 1), (27, -1)]⟩,
  ⟨[(3, 1), (9, -1), (18, -1)], [(0, 1), (3, 1)], [(7, 2), (12, -2), (24, 1), (26, -1), (27, 1)]⟩,
  ⟨[(5, -1), (16, 1), (17, 1), (20, 1)], [(4, -1), (5, 1), (8, 1), (9, 1)], [(20, -1), (21, 1), (22, 1), (23, 1)]⟩,
  ⟨[(5, 1), (15, -1)], [(0, 1), (1, -1), (8, 1), (9, 1)], [(4, 1), (5, 1), (6, -1), (7, -1), (20, -1), (21, 1), (22, 1), (23, 1)]⟩,
  ⟨[(14, 1)], [(1, 1), (2, -1), (9, 1), (10, -1)], [(2, 2), (8, 1), (9, 1), (10, -1), (11, 1), (16, -1), (17, 1), (18, -1), (19, -1), (22, 2), (26, -2)]⟩,
  ⟨[(4, 1), (6, 1), (12, -1), (18, 1)], [(0, 1), (1, -1), (5, 1), (6, 1)], [(6, 2), (24, 1), (26, 1), (27, -1)]⟩,
  ⟨[(5, -1), (17, 1), (20, 1)], [(4, 1), (5, -1), (8, -1), (9, 1)], [(0, 2), (8, 2), (20, -1), (21, 1), (22, 1), (23, 1), (24, -2)]⟩,
  ⟨[(9, -1), (12, 1), (18, -1)], [(2, 1), (3, 1)], [(14, -2), (19, 2), (24, -1), (26, 1), (27, 1)]⟩,
  ⟨[(6, -1), (11, 1)], [(1, 1), (3, -1), (9, 1), (10, 1)], [(11, 2), (14, 2), (24, 1), (26, -1), (27, -1)]⟩,
  ⟨[(4, 1)], [(0, -1), (1, 1), (4, 1), (5, -1)], [(4, 1), (5, -1), (6, 1), (7, 1), (24, 2)]⟩,
  ⟨[(0, 1), (5, 1)], [(0, -1), (1, 1), (9, 1), (11, 1)], [(0, -2), (7, 2), (24, 1), (26, -1), (27, 1)]⟩,
  ⟨[(5, 1), (7, 1), (17, -1), (20, -1)], [(4, 1), (5, -1), (9, 1), (10, 1)], [(8, 2), (24, -1), (26, -1), (27, 1)]⟩,
  ⟨[(0, 1), (9, 1), (13, 1), (18, 1)], [(1, -1), (2, 1), (5, 1), (7, 1)], [(19, 2), (24, -1), (26, 1), (27, 1)]⟩,
  ⟨[(20, 1)], [(9, 1)], [(0, -2), (1, -2), (2, -2), (3, 2), (8, -2), (9, -2), (10, 2), (11, -2), (20, 2), (21, -2), (22, -2), (23, -2), (25, 2)]⟩,
  ⟨[(8, -1), (14, 1), (16, 1), (20, -1)], [(5, -1), (6, 1), (8, 1), (9, 1)], [(22, 2), (24, -1), (26, -1), (27, 1)]⟩,
  ⟨[(2, 1), (8, 1), (20, 1)], [(10, 1), (11, 1)], [(2, 2), (11, 2), (24, 1), (26, -1), (27, -1)]⟩,
  ⟨[(3, -1), (10, -1), (15, 1), (18, 1)], [(1, -1), (3, 1), (4, 1), (5, 1)], [(12, -2), (24, 1), (26, -1), (27, 1)]⟩,
  ⟨[(6, 1)], [(1, 1), (2, 1), (9, 1), (10, 1)], [(6, -2), (8, 1), (9, 1), (10, 1), (11, 1), (14, 2), (16, -1), (17, 1), (18, 1), (19, -1), (26, -2)]⟩,
  ⟨[(3, 1), (4, 1), (15, -1), (18, -1)], [(0, -1), (1, 1), (4, 1), (5, 1)], [(4, 1), (5, 1), (6, -1), (7, -1)]⟩,
  ⟨[(7, 1)], [(5, 1), (6, 1), (9, -1), (10, -1)], [(8, 1), (9, 1), (10, 1), (11, 1), (26, -2)]⟩,
  ⟨[(4, -1), (7, 1), (13, -1), (16, 1), (19, 1)], [(4, 1), (6, 1)], [(24, 1), (26, 1), (27, -1)]⟩,
  ⟨[(5, 1), (6, 1)], [(0, -1), (1, 1), (9, 1), (10, 1)], [(6, 2), (8, -2), (24, 1), (26, 1), (27, -1)]⟩,
  ⟨[(6, -1), (12, 1), (13, 1), (18, -1)], [(1, 1), (2, -1), (5, 1), (6, 1)], [(16, -1), (17, 1), (18, 1), (19, -1)]⟩,
  ⟨[(6, 1), (12, -1), (18, 1)], [(1, 1), (2, 1), (5, -1), (6, -1)], [(6, 2), (14, -2), (16, 1), (17, -1), (18, -1), (19, 1), (26, 2)]⟩,
  ⟨[(0, 1), (9, 1), (10, 1), (18, 1)], [(1, 1), (3, -1), (5, 1), (7, 1)], [(12, -1), (13, 1), (14, -1), (15, 1)]⟩,
  ⟨[(2, 1), (7, -1), (11, 1), (20, 1)], [(5, -1), (7, 1), (9, 1), (10, 1)], [(11, -2), (24, -1), (26, 1), (27, 1)]⟩,
  ⟨[(18, 1)], [(1, 1)], [(4, 2), (5, 2), (6, -2), (7, -2), (12, 2), (13, -2), (14, 2), (15, -2), (16, -2), (17, 2), (18, 2), (19, -2), (25, 2)]⟩
]

def termsPart1 : List (Term 21 12 28 ℤ) := [
  ⟨[(3, 1), (4, 1), (5, -1)], [(0, -1), (1, 1)], [(4, -2), (6, 2), (7, 2)]⟩,
  ⟨[(0, 1)], [(1, 1), (3, 1), (9, 1), (11, 1)], [(0, 1), (1, 1), (2, 1), (3, 1), (7, -2), (12, 1), (13, -1), (14, 1), (15, -1), (19, -2), (27, -2)]⟩,
  ⟨[(12, 1), (13, 1), (14, -1)], [(1, 1), (2, -1)], [(16, 2), (18, -2), (19, 2)]⟩,
  ⟨[(9, 1), (10, 1), (11, -1)], [(1, 1), (3, -1)], [(12, 2), (14, 2), (15, -2)]⟩,
  ⟨[(6, -1), (14, 1)], [(1, -1), (2, 1), (9, 1), (10, 1)], [(8, 1), (9, 1), (10, -1), (11, 1), (16, -1), (17, 1), (18, 1), (19, -1)]⟩,
  ⟨[(2, 1), (11, 1), (16, -1), (20, 1)], [(5, -1), (7, 1), (8, 1), (9, 1)], [(23, -2), (24, 1), (26, -1), (27, 1)]⟩,
  ⟨[(7, 1), (8, 1), (14, -1), (20, 1)], [(5, 1), (6, -1), (9, 1), (10, 1)], [(8, 1), (9, 1), (10, -1), (11, 1)]⟩,
  ⟨[(5, 1)], [(0, -1), (1, 1), (8, -1), (9, 1)], [(0, 2), (4, -1), (5, 1), (6, -1), (7, -1), (8, 2), (20, -1), (21, 1), (22, 1), (23, 1), (24, -2)]⟩,
  ⟨[(6, 1), (10, -1), (12, -1), (18, 1)], [(1, -1), (3, 1), (5, 1), (6, 1)], [(14, -2), (24, -1), (26, 1), (27, 1)]⟩,
  ⟨[(11, 1), (15, -1)], [(1, 1), (3, -1), (8, 1), (9, 1)], [(12, 2), (23, 2), (24, -1), (26, 1), (27, -1)]⟩,
  ⟨[(1, 1), (8, -1), (14, 1), (20, -1)], [(5, -1), (6, 1), (9, 1), (11, 1)], [(2, 2), (24, 1), (26, -1), (27, -1)]⟩,
  ⟨[(1, 1)], [(5, 1), (7, 1), (9, -1), (11, -1)], [(0, 1), (1, 1), (2, 1), (3, 1), (27, -2)]⟩,
  ⟨[(13, 1)], [(1, 1), (2, -1), (5, -1), (6, 1)], [(16, 1), (17, -1), (18, 1), (19, 1), (26, 2)]⟩,
  ⟨[(0, 1), (11, 1)], [(1, -1), (3, 1), (9, 1), (11, 1)], [(0, -1), (1, -1), (2, -1), (3, 1), (12, -1), (13, 1), (14, -1), (15, 1)]⟩,
  ⟨[(0, 1), (4, 1), (9, 1), (18, 1)], [(0, 1), (1, -1), (5, 1), (7, 1)], [(7, 2), (24, 1), (26, -1), (27, 1)]⟩,
  ⟨[(10, 1)], [(1, 1), (3, -1), (5, -1), (7, 1)], [(12, 1), (13, -1), (14, 1), (15, 1), (27, -2)]⟩,
  ⟨[(1, 1), (7, 1), (10, 1), (13, -1), (19, 1)], [(6, 1), (7, 1)], [(24, -1), (26, 1), (27, 1)]⟩,
  ⟨[(1, 1), (5, 1), (17, -1), (20, -1)], [(4, 1), (5, -1), (9, 1), (11, 1)], [(0, 2), (24, -1), (26, 1), (27, -1)]⟩,
  ⟨[(15, 1)], [(0, 1), (1, 1), (8, 1), (9, 1)], [(4, 1), (5, 1), (6, -1), (7, -1), (12, 2), (16, -2), (20, 1), (21, 1), (22, 1), (23, 1), (24, -2)]⟩,
  ⟨[(14, 1), (15, 1)], [(1, 1), (2, -1), (8, 1), (9, 1)], [(16, 2), (22, -2), (24, 1), (26, 1), (27, -1)]⟩,
  ⟨[(8, 1), (17, 1), (20, 1)], [(8, 1), (10, 1)], [(8, 2), (22, 2), (24, -1), (26, -1), (27, 1)]⟩,
  ⟨[(0, 1), (9, 1), (18, 1)], [(1, 1), (3, 1), (5, -1), (7, -1)], [(7, 2), (12, -1), (13, 1), (14, -1), (15, 1), (19, 2), (27, 2)]⟩,
  ⟨[(19, 1)], [(5, 1)], [(25, 2)]⟩
]

def terms : List (Term 21 12 28 ℤ) :=
  termsPart0 ++ termsPart1

/-- `2` times the integer tensor `⟨7, 3, 4⟩`, listed slice by slice. -/
def target : Fin 21 → Slice 12 28 ℤ :=
  StructuredMatMul.denseSlices fun i j o => 2 * (Tensor.matMul 7 3 4 : Tensor _ _ _ ℤ) i j o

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

theorem slice16 : checkSlice terms 16 (target 16) = true := by
  decide +kernel

theorem slice17 : checkSlice terms 17 (target 17) = true := by
  decide +kernel

theorem slice18 : checkSlice terms 18 (target 18) = true := by
  decide +kernel

theorem slice19 : checkSlice terms 19 (target 19) = true := by
  decide +kernel

theorem slice20 : checkSlice terms 20 (target 20) = true := by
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
  · exact slice16
  · exact slice17
  · exact slice18
  · exact slice19
  · exact slice20

theorem length_terms : terms.length = 63 := by
  decide +kernel

theorem matMul_cast (S : Type) [CommRing S] :
    (fun i j o => ((Tensor.matMul 7 3 4 : Tensor _ _ _ ℤ) i j o : S)) = Tensor.matMul 7 3 4 := by
  funext i j o
  simp only [Tensor.matMul]
  split_ifs <;> simp

theorem rank_le (S : Type) [CommRing S] (hD : IsUnit ((2 : ℤ) : S)) :
    tensorRank (Tensor.matMul 7 3 4 : Tensor _ _ _ S) ≤ 63 := by
  have h := StructuredMatMul.tensorRank_le_of_check (Tensor.matMul 7 3 4) 2 terms checked S hD
  rwa [matMul_cast, length_terms] at h

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 3) :
    OpenTanuki.bilinearBorderRank (Catalogue.matrixMultiplication R 3 4 7) ≤ 63 := by
  have h3 : ((3 : ℕ) : R) = 0 := hcard ▸ Nat.cast_card_eq_zero R
  have h2 : (2 : R) ≠ 0 := by
    intro h
    apply one_ne_zero (α := R)
    push_cast at h3
    linear_combination h3 - h
  rw [bilinearBorderRank_of_eval _ _ fun _ _ => rfl]
  refine (borderRank_le_tensorRank _).trans ?_
  rw [Tensor.tensorRank_matMul_cycle 7 3 4]
  exact rank_le R (by rw [show ((2 : ℤ) : R) = 2 by norm_num]; exact isUnit_iff_ne_zero.mpr h2)

end MatrixAlgebras.R002202