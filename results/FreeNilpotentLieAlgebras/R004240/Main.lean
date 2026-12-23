import OpenTanuki.Catalogue.StructureConstants
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, the bracket of the free nilpotent Lie algebra of class four on two
generators has tensor rank at most eleven. Its Hall basis is `x`, `y`, `u = [x, y]`,
`[x, u]`, `[y, u]`, `[x, [x, u]]`, `[y, [x, u]]`, `[y, [y, u]]`, and by the Jacobi identity
`[x, [y, u]] = [y, [x, u]]`. Five terms compute the brackets among `x`, `y`, and `u` over every
ring in which two is a unit, and the brackets of `x` and `y` with `[x, u]` and `[y, u]` are two
products of linear polynomials, three terms each. -/

namespace FreeNilpotentLieAlgebras.R004240

open OpenTanuki SparseDecomposition

/-- The nonzero brackets of Hall basis elements, each listed as the indices of the two factors,
the index of the bracket, and its coefficient. -/
def products : List (ℕ × ℕ × ℕ × ℤ) :=
  [(0, 1, 2, 1), (0, 2, 3, 1), (0, 3, 5, 1), (0, 4, 6, 1), (1, 0, 2, -1), (1, 2, 4, 1), (1, 3, 6, 1), (1, 4, 7, 1), (2, 0, 3, -1), (2, 1, 4, -1), (3, 0, 5, -1), (3, 1, 6, -1), (4, 0, 6, -1), (4, 1, 7, -1)]

/-- The structure constants of the bracket in the Hall basis. -/
def c : Fin 8 → Fin 8 → Fin 8 → ℤ := fun i j k =>
  ((products.filter fun p => p.1 = i.val ∧ p.2.1 = j.val ∧ p.2.2.1 = k.val).map
    fun p => p.2.2.2).sum

/-- Eleven terms of a decomposition of 2 times the tensor. -/
def terms : List (Term 8 8 8 ℤ) := [
  ⟨[(0, 1), (1, -1)], [(0, 1), (1, 1)], [(2, 1), (4, 1)]⟩,
  ⟨[(0, 1), (1, 1)], [(0, 1), (1, -1)], [(2, -1), (4, 1)]⟩,
  ⟨[(0, 1), (2, -1)], [(0, 1), (2, 1)], [(3, 1), (4, -1)]⟩,
  ⟨[(0, 1), (2, 1)], [(0, 1), (2, -1)], [(3, -1), (4, -1)]⟩,
  ⟨[(1, 1), (2, -1)], [(1, 1), (2, 1)], [(4, 2)]⟩,
  ⟨[(0, 1)], [(3, 1)], [(5, 2), (6, -2)]⟩,
  ⟨[(1, 1)], [(4, 1)], [(6, -2), (7, 2)]⟩,
  ⟨[(0, 1), (1, 1)], [(3, 1), (4, 1)], [(6, 2)]⟩,
  ⟨[(3, 1)], [(0, 1)], [(5, -2), (6, 2)]⟩,
  ⟨[(4, 1)], [(1, 1)], [(6, 2), (7, -2)]⟩,
  ⟨[(3, 1), (4, 1)], [(0, 1), (1, 1)], [(6, -2)]⟩]

/-- The sparse checker accepts the terms. -/
theorem checked : check terms
    (StructuredMatMul.denseSlices fun i j o => 2 * Tensor.structureConstants (R := ℤ) c i j o) = true := by
  decide +kernel

/-- Over every commutative ring in which 2 is a unit, the tensor rank is at most eleven. -/
theorem rank_le (S : Type*) [CommRing S] (hD : IsUnit (2 : S)) :
    tensorRank (Tensor.structureConstants (R := S) c) ≤ 11 :=
  Tensor.tensorRank_structureConstants_le_of_check c 2 terms checked S (by exact_mod_cast hD)

/-- Over the complex numbers, the tensor rank is at most eleven. -/
theorem main : tensorRank (Tensor.structureConstants (R := ℂ) c) ≤ 11 :=
  rank_le ℂ (isUnit_iff_ne_zero.mpr (by norm_num))

end FreeNilpotentLieAlgebras.R004240
