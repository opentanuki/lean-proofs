import OpenTanuki.Catalogue.StructureConstants
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, multiplication in `Π(A₃)` has tensor rank at most twenty-one.
There are twenty-one nonzero products of basis elements, and one term for each gives a
decomposition. -/

namespace PreprojectiveAlgebrasTypeA.R004269

open OpenTanuki SparseDecomposition

/-- The nonzero products of basis elements of `Π(A₃)`, in the basis of the idempotents `e₁, e₂, e₃`, the arrows `a₁, a₂, a₁*, a₂*`, and the paths
`a₁a₂`, `a₂*a₁*`, `a₁*a₁ = a₂a₂*`, each
listed as the indices of the two factors, the index of the product, and its coefficient. -/
def products : List (ℕ × ℕ × ℕ × ℤ) :=
  [(0, 0, 0, 1), (0, 3, 3, 1), (0, 7, 7, 1), (1, 1, 1, 1), (1, 4, 4, 1), (1, 5, 5, 1), (1, 9, 9, 1), (2, 2, 2, 1), (2, 6, 6, 1), (2, 8, 8, 1), (3, 1, 3, 1), (3, 4, 7, 1), (4, 2, 4, 1), (4, 6, 9, 1), (5, 0, 5, 1), (5, 3, 9, 1), (6, 1, 6, 1), (6, 5, 8, 1), (7, 2, 7, 1), (8, 0, 8, 1), (9, 1, 9, 1)]

/-- The structure constants given by these products. -/
def c : Fin 10 → Fin 10 → Fin 10 → ℤ := fun i j k =>
  ((products.filter fun p => p.1 = i.val ∧ p.2.1 = j.val ∧ p.2.2.1 = k.val).map
    fun p => p.2.2.2).sum

/-- The terms of a decomposition. -/
def terms : List (Term 10 10 10 ℤ) := [
  ⟨[(0, 1)], [(0, 1)], [(0, 1)]⟩,
  ⟨[(0, 1)], [(3, 1)], [(3, 1)]⟩,
  ⟨[(0, 1)], [(7, 1)], [(7, 1)]⟩,
  ⟨[(1, 1)], [(1, 1)], [(1, 1)]⟩,
  ⟨[(1, 1)], [(4, 1)], [(4, 1)]⟩,
  ⟨[(1, 1)], [(5, 1)], [(5, 1)]⟩,
  ⟨[(1, 1)], [(9, 1)], [(9, 1)]⟩,
  ⟨[(2, 1)], [(2, 1)], [(2, 1)]⟩,
  ⟨[(2, 1)], [(6, 1)], [(6, 1)]⟩,
  ⟨[(2, 1)], [(8, 1)], [(8, 1)]⟩,
  ⟨[(3, 1)], [(1, 1)], [(3, 1)]⟩,
  ⟨[(3, 1)], [(4, 1)], [(7, 1)]⟩,
  ⟨[(4, 1)], [(2, 1)], [(4, 1)]⟩,
  ⟨[(4, 1)], [(6, 1)], [(9, 1)]⟩,
  ⟨[(5, 1)], [(0, 1)], [(5, 1)]⟩,
  ⟨[(5, 1)], [(3, 1)], [(9, 1)]⟩,
  ⟨[(6, 1)], [(1, 1)], [(6, 1)]⟩,
  ⟨[(6, 1)], [(5, 1)], [(8, 1)]⟩,
  ⟨[(7, 1)], [(2, 1)], [(7, 1)]⟩,
  ⟨[(8, 1)], [(0, 1)], [(8, 1)]⟩,
  ⟨[(9, 1)], [(1, 1)], [(9, 1)]⟩]

/-- The sparse checker accepts the terms. -/
theorem checked : check terms
    (StructuredMatMul.denseSlices fun i j o => 1 * Tensor.structureConstants (R := ℤ) c i j o) = true := by
  decide +kernel

/-- Over every commutative ring, the tensor rank is at most twenty-one. -/
theorem rank_le (S : Type*) [CommRing S] : tensorRank (Tensor.structureConstants (R := S) c) ≤ 21 :=
  Tensor.tensorRank_structureConstants_le_of_check c 1 terms checked S
    (by simp only [Int.cast_one, isUnit_one])

/-- Over the complex numbers, the tensor rank is at most twenty-one. -/
theorem main : tensorRank (Tensor.structureConstants (R := ℂ) c) ≤ 21 :=
  rank_le ℂ

end PreprojectiveAlgebrasTypeA.R004269
