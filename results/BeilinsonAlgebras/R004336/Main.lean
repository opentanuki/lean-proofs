import OpenTanuki.Catalogue.StructureConstants
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, multiplication in `B(2, 2)` has tensor rank at most twenty.
One term for each nonzero product of basis elements, except that the four products of
an arrow from `0` to `1` and an arrow from `1` to `2` are computed with three terms as
multiplication of two linear forms, gives a decomposition. -/

namespace BeilinsonAlgebras.R004336

open OpenTanuki SparseDecomposition

/-- The nonzero products of basis elements of `B(2, 2)`, in the basis of the paths from `i` to `j ≥ i`, identified with the monomials of degree
`j − i` in two commuting variables, ordered by `(i, j)` and then lexicographically, each
listed as the indices of the two factors, the index of the product, and its coefficient. -/
def products : List (ℕ × ℕ × ℕ × ℤ) :=
  [(0, 0, 0, 1), (0, 1, 1, 1), (0, 2, 2, 1), (0, 3, 3, 1), (0, 4, 4, 1), (0, 5, 5, 1), (1, 6, 1, 1), (1, 7, 3, 1), (1, 8, 4, 1), (2, 6, 2, 1), (2, 7, 4, 1), (2, 8, 5, 1), (3, 9, 3, 1), (4, 9, 4, 1), (5, 9, 5, 1), (6, 6, 6, 1), (6, 7, 7, 1), (6, 8, 8, 1), (7, 9, 7, 1), (8, 9, 8, 1), (9, 9, 9, 1)]

/-- The structure constants given by these products. -/
def c : Fin 10 → Fin 10 → Fin 10 → ℤ := fun i j k =>
  ((products.filter fun p => p.1 = i.val ∧ p.2.1 = j.val ∧ p.2.2.1 = k.val).map
    fun p => p.2.2.2).sum

/-- The terms of a decomposition. -/
def terms : List (Term 10 10 10 ℤ) := [
  ⟨[(0, 1)], [(0, 1)], [(0, 1)]⟩,
  ⟨[(0, 1)], [(1, 1)], [(1, 1)]⟩,
  ⟨[(0, 1)], [(2, 1)], [(2, 1)]⟩,
  ⟨[(0, 1)], [(3, 1)], [(3, 1)]⟩,
  ⟨[(0, 1)], [(4, 1)], [(4, 1)]⟩,
  ⟨[(0, 1)], [(5, 1)], [(5, 1)]⟩,
  ⟨[(1, 1)], [(6, 1)], [(1, 1)]⟩,
  ⟨[(2, 1)], [(6, 1)], [(2, 1)]⟩,
  ⟨[(3, 1)], [(9, 1)], [(3, 1)]⟩,
  ⟨[(4, 1)], [(9, 1)], [(4, 1)]⟩,
  ⟨[(5, 1)], [(9, 1)], [(5, 1)]⟩,
  ⟨[(6, 1)], [(6, 1)], [(6, 1)]⟩,
  ⟨[(6, 1)], [(7, 1)], [(7, 1)]⟩,
  ⟨[(6, 1)], [(8, 1)], [(8, 1)]⟩,
  ⟨[(7, 1)], [(9, 1)], [(7, 1)]⟩,
  ⟨[(8, 1)], [(9, 1)], [(8, 1)]⟩,
  ⟨[(9, 1)], [(9, 1)], [(9, 1)]⟩,
  ⟨[(1, 1)], [(7, 1)], [(3, 1), (4, -1)]⟩,
  ⟨[(2, 1)], [(8, 1)], [(4, -1), (5, 1)]⟩,
  ⟨[(1, 1), (2, 1)], [(7, 1), (8, 1)], [(4, 1)]⟩]

/-- The sparse checker accepts the terms. -/
theorem checked : check terms
    (StructuredMatMul.denseSlices fun i j o => 1 * Tensor.structureConstants (R := ℤ) c i j o) = true := by
  decide +kernel

/-- Over every commutative ring, the tensor rank is at most twenty. -/
theorem rank_le (S : Type*) [CommRing S] : tensorRank (Tensor.structureConstants (R := S) c) ≤ 20 :=
  Tensor.tensorRank_structureConstants_le_of_check c 1 terms checked S
    (by simp only [Int.cast_one, isUnit_one])

/-- Over the complex numbers, the tensor rank is at most twenty. -/
theorem main : tensorRank (Tensor.structureConstants (R := ℂ) c) ≤ 20 :=
  rank_le ℂ

end BeilinsonAlgebras.R004336
