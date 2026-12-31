import Catalogue.MatrixAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Catalogue.StructuredMatMul
import OpenTanuki.Catalogue.MatMulCycle

/-! A decomposition of `1` times the tensor `⟨4, 2, 6⟩` into 39 products of linear forms, with integer coefficients, bounds the tensor rank of that tensor by 39; cyclic symmetry and transposition carry the bound to the permuted product, and border rank is at most tensor rank. -/

namespace MatrixAlgebras.R001499
open OpenTanuki Catalogue SparseDecomposition

def termsPart0 : List (Term 8 12 24 ℤ) := [
  ⟨[(1, 1)], [(6, 1)], [(0, 1), (1, -1), (11, -3), (18, -1), (23, 3)]⟩,
  ⟨[(0, 1)], [(0, 1)], [(0, 1), (5, -1), (6, -1), (17, 1), (18, 1)]⟩,
  ⟨[(3, 1)], [(1, 1), (7, 1)], [(2, 1), (6, -1), (7, 1), (8, -1), (11, 1), (18, 1), (19, -1), (23, -1)]⟩,
  ⟨[(2, 1), (3, -1)], [(1, 1)], [(1, -1), (3, -1), (4, 2), (7, 1), (9, -1), (11, -1), (12, 1), (13, -1), (16, -2), (23, 1)]⟩,
  ⟨[(5, 1)], [(8, 1)], [(2, -1), (11, -1), (12, 1), (13, -1), (14, 1), (20, -1), (23, 1)]⟩,
  ⟨[(4, 1)], [(2, 1)], [(2, 1), (3, 1), (4, -1), (8, -1), (11, 1), (12, -1), (14, 1), (15, -1), (16, 1), (23, -1)]⟩,
  ⟨[(6, 1), (7, -1)], [(9, 1)], [(3, -2), (4, 3), (10, -1), (15, 1), (16, -3), (19, 1), (21, -1), (22, 1)]⟩,
  ⟨[(6, 1)], [(3, 1), (9, 1)], [(3, 1), (4, -1), (9, -1), (16, 1), (20, -1), (21, 1)]⟩,
  ⟨[(1, -1), (3, 1), (5, -1), (7, 1)], [(4, 1), (10, 1)], [(4, 1), (16, -3), (22, -1)]⟩,
  ⟨[(0, -1), (1, 1), (2, 1), (3, -1), (4, -1), (5, 1), (6, 1), (7, -1)], [(4, 1)], [(3, 1), (4, -1), (11, -1), (17, 1), (23, 1)]⟩,
  ⟨[(2, 1), (3, -1), (6, 1), (7, -1)], [(11, 1)], [(4, -1), (5, 1), (10, 1), (11, -1), (16, 2), (17, -2)]⟩,
  ⟨[(2, 1), (6, 1)], [(5, 1), (11, 1)], [(11, -2), (17, 2), (18, -1), (23, 3)]⟩,
  ⟨[(0, 1), (1, -1), (2, 1), (3, -1)], [(6, 1), (7, 1)], [(1, -1), (11, -1), (12, 1), (23, 1)]⟩,
  ⟨[(0, 1), (2, 1)], [(0, 1), (1, 1), (6, 1), (7, 1)], [(2, -1), (6, 1), (11, -1), (18, -1), (23, 1)]⟩,
  ⟨[(0, -1), (2, -1), (3, 1)], [(1, 1), (6, 1), (7, 1)], [(1, -1), (6, 1), (11, -1), (18, -1), (23, 1)]⟩,
  ⟨[(2, 1), (3, -1), (4, 1), (5, -1)], [(7, 1), (8, 1)], [(11, -1), (12, 1), (13, -1), (23, 1)]⟩,
  ⟨[(2, 1), (4, 1)], [(1, 1), (2, 1), (7, 1), (8, 1)], [(2, -1), (8, 1)]⟩,
  ⟨[(2, -1), (3, 1), (4, -1)], [(1, 1), (7, 1), (8, 1)], [(2, -1), (8, 1), (11, -1), (12, 1), (13, -1), (23, 1)]⟩,
  ⟨[(5, 1), (7, 1)], [(2, 1), (3, 1), (8, 1), (9, 1)], [(20, 1)]⟩,
  ⟨[(4, 1), (5, -1), (6, 1), (7, -1)], [(2, 1), (3, 1)], [(3, -1), (4, 1), (15, 1), (16, -1)]⟩,
  ⟨[(5, -1), (6, 1), (7, -1)], [(2, -1), (3, -1), (9, -1)], [(3, -1), (4, 1), (15, 1), (16, -1), (20, -1)]⟩,
  ⟨[(1, -1), (3, 1), (5, -1), (7, 2)], [(9, 1), (10, 1)], [(10, -1), (11, 1), (22, 1), (23, -1)]⟩,
  ⟨[(0, -1), (2, 1), (4, -1), (6, 2)], [(3, 1), (4, 1)], [(3, -1)]⟩,
  ⟨[(1, -1), (3, 1), (5, -1), (6, 1), (7, 1)], [(4, 1), (9, -1)], [(3, 1), (4, -1), (10, -1), (16, 1), (22, 1)]⟩,
  ⟨[(1, -1), (3, 2), (5, -1), (7, 2)], [(10, 1), (11, 1)], [(4, -1), (10, 1), (16, 2)]⟩,
  ⟨[(0, -1), (2, 2), (4, -1), (6, 2)], [(4, 1), (5, 1)], [(11, 1), (17, -1), (23, -1)]⟩,
  ⟨[(1, -1), (2, 1), (3, 1), (5, -1), (6, 1), (7, 1)], [(4, 1), (11, -1)], [(4, -1), (10, 1), (11, -1), (16, 2), (17, 1), (23, 1)]⟩,
  ⟨[(1, 1), (3, 1), (7, 1)], [(0, 1), (5, 1), (6, 1), (11, 1)], [(4, -1), (11, 2), (16, 1), (18, 1), (23, -2)]⟩,
  ⟨[(0, 1), (1, -1), (2, 1), (3, -1), (6, 1), (7, -1)], [(0, 1), (5, 1)], [(5, 1), (11, 1), (17, -1), (23, -1)]⟩,
  ⟨[(1, -1), (2, 1), (3, -1), (6, 1), (7, -1)], [(0, -1), (5, -1), (11, -1)], [(5, 1), (11, -2), (17, -1), (18, -1), (23, 2)]⟩,
  ⟨[(3, 1), (7, 1)], [(7, 1), (9, 1)], [(19, 1)]⟩,
  ⟨[(2, 1), (6, 1)], [(1, 1), (3, 1)], [(3, 1), (4, -2), (9, 1), (16, 2)]⟩,
  ⟨[(3, 1), (6, 1)], [(1, 1), (9, -1)], [(3, -1), (4, 2), (9, -1), (16, -2), (19, 1)]⟩,
  ⟨[(1, 1), (3, 1), (5, 1)], [(0, 1), (1, 1), (2, 1), (6, 1), (7, 1), (8, 1)], [(2, 1)]⟩,
  ⟨[(0, 1), (1, -1), (2, 1), (3, -1), (4, 1), (5, -1)], [(0, 1), (1, 1), (2, 1)], [(11, -1), (12, 1), (23, 1)]⟩,
  ⟨[(0, 1), (1, -1), (2, 1), (3, -1), (5, -1)], [(0, -1), (1, -1), (2, -1), (6, -1), (7, -1)], [(2, -1), (11, -1), (12, 1), (23, 1)]⟩,
  ⟨[(2, 2), (3, -2), (4, -1), (5, 1), (6, 3), (7, -3)], [(6, 1), (9, 1), (10, 1), (11, 1)], [(11, 1), (23, -1)]⟩,
  ⟨[(2, 2), (4, -1), (6, 3)], [(0, 1), (3, 1), (4, 1), (5, 1), (6, 1), (9, 1), (10, 1), (11, 1)], [(4, 1), (16, -1)]⟩,
  ⟨[(1, 1), (2, -2), (3, 1), (4, 1), (6, -3), (7, 1)], [(0, 1), (5, 1), (6, 1), (9, 1), (10, 1), (11, 1)], [(4, 1), (11, 1), (16, -1), (23, -1)]⟩
]

def terms : List (Term 8 12 24 ℤ) :=
  termsPart0

/-- `1` times the integer tensor `⟨4, 2, 6⟩`, listed slice by slice. -/
def target : Fin 8 → Slice 12 24 ℤ :=
  StructuredMatMul.denseSlices fun i j o => 1 * (Tensor.matMul 4 2 6 : Tensor _ _ _ ℤ) i j o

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

theorem length_terms : terms.length = 39 := by
  decide +kernel

theorem matMul_cast (S : Type) [CommRing S] :
    (fun i j o => ((Tensor.matMul 4 2 6 : Tensor _ _ _ ℤ) i j o : S)) = Tensor.matMul 4 2 6 := by
  funext i j o
  simp only [Tensor.matMul]
  split_ifs <;> simp

theorem rank_le (S : Type) [CommRing S] (hD : IsUnit ((1 : ℤ) : S)) :
    tensorRank (Tensor.matMul 4 2 6 : Tensor _ _ _ S) ≤ 39 := by
  have h := StructuredMatMul.tensorRank_le_of_check (Tensor.matMul 4 2 6) 1 terms checked S hD
  rwa [matMul_cast, length_terms] at h

/-- Transposing a product of matrices: `⟨p, n, m⟩` is `⟨m, n, p⟩` with its first two modes swapped
and all indices transposed. -/
theorem matMul_swap_reindex {R : Type*} [CommRing R] (m n p : ℕ) :
    ((Tensor.matMul m n p : Tensor _ _ _ R).swap).reindex (Tensor.rowMajorTranspose p n)
      (Tensor.rowMajorTranspose n m) (Tensor.rowMajorTranspose p m) = Tensor.matMul p n m := by
  funext x y z
  obtain ⟨⟨k, j⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨j', i⟩, rfl⟩ := finProdFinEquiv.surjective y
  obtain ⟨⟨k', i'⟩, rfl⟩ := finProdFinEquiv.surjective z
  simp only [Tensor.reindex, Tensor.swap, Tensor.rowMajorTranspose, Equiv.trans_apply,
    Equiv.symm_apply_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, Tensor.matMul_apply]
  by_cases h1 : i = i' <;> by_cases h2 : j = j' <;> by_cases h3 : k = k' <;> simp_all [eq_comm]

/-- The tensors `⟨m, n, p⟩` and `⟨p, n, m⟩` have the same rank. -/
theorem tensorRank_matMul_transpose {R : Type*} [CommRing R] (m n p : ℕ) :
    tensorRank (Tensor.matMul p n m : Tensor _ _ _ R) = tensorRank (Tensor.matMul m n p : Tensor _ _ _ R) := by
  rw [← matMul_swap_reindex m n p]
  exact (tensorRank_reindex_eq _ _ _ _).trans (tensorRank_swap _)

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 3) :
    OpenTanuki.bilinearBorderRank (Catalogue.matrixMultiplication R 2 4 6) ≤ 39 := by
  have _ := hcard
  rw [bilinearBorderRank_of_eval _ _ fun _ _ => rfl]
  refine (borderRank_le_tensorRank _).trans ?_
  rw [Tensor.tensorRank_matMul_cycle 6 2 4, tensorRank_matMul_transpose 4 2 6]
  exact rank_le R (by simp)

end MatrixAlgebras.R001499