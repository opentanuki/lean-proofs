import OpenTanuki.Catalogue.StructureConstants
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, the bracket of the filiform Lie algebra `L₅,₆` has tensor rank at
most seven. Its nonzero brackets are `[x₁, x₂] = x₃`, `[x₁, x₃] = x₄`, `[x₁, x₄] = x₅`, and
`[x₂, x₃] = x₅` up to antisymmetry. Five terms compute the three brackets among `x₁, x₂, x₃` over
every ring in which two is a unit, and two more terms compute `[x₁, x₄]`. -/

namespace ClassifiedNilpotentLieAlgebras.R004211

open OpenTanuki SparseDecomposition

/-- The nonzero brackets of basis elements of `L₅,₆`, each listed as the indices of the two
factors, the index of the bracket, and its coefficient. -/
def products : List (ℕ × ℕ × ℕ × ℤ) :=
  [(0, 1, 2, 1), (0, 2, 3, 1), (0, 3, 4, 1), (1, 0, 2, -1), (1, 2, 4, 1), (2, 0, 3, -1), (2, 1, 4, -1), (3, 0, 4, -1)]

/-- The structure constants of the bracket of `L₅,₆` in the basis `x₁, …, x₅`. -/
def c : Fin 5 → Fin 5 → Fin 5 → ℤ := fun i j k =>
  ((products.filter fun p => p.1 = i.val ∧ p.2.1 = j.val ∧ p.2.2.1 = k.val).map
    fun p => p.2.2.2).sum

/-- Seven terms of a decomposition of 2 times the tensor. -/
def terms : List (Term 5 5 5 ℤ) := [
  ⟨[(0, 1), (1, -1)], [(0, 1), (1, 1)], [(2, 1), (4, 1)]⟩,
  ⟨[(0, 1), (1, 1)], [(0, 1), (1, -1)], [(2, -1), (4, 1)]⟩,
  ⟨[(0, 1), (2, -1)], [(0, 1), (2, 1)], [(3, 1), (4, -1)]⟩,
  ⟨[(0, 1), (2, 1)], [(0, 1), (2, -1)], [(3, -1), (4, -1)]⟩,
  ⟨[(1, 1), (2, -1)], [(1, 1), (2, 1)], [(4, 2)]⟩,
  ⟨[(0, 1)], [(3, 1)], [(4, 2)]⟩,
  ⟨[(3, 1)], [(0, 1)], [(4, -2)]⟩]

/-- The sparse checker accepts the terms. -/
theorem checked : check terms
    (StructuredMatMul.denseSlices fun i j o => 2 * Tensor.structureConstants (R := ℤ) c i j o) = true := by
  decide +kernel

/-- Over every commutative ring in which 2 is a unit, the tensor rank is at most seven. -/
theorem rank_le (S : Type*) [CommRing S] (hD : IsUnit (2 : S)) :
    tensorRank (Tensor.structureConstants (R := S) c) ≤ 7 :=
  Tensor.tensorRank_structureConstants_le_of_check c 2 terms checked S (by exact_mod_cast hD)

/-- Over the complex numbers, the tensor rank is at most seven. -/
theorem main : tensorRank (Tensor.structureConstants (R := ℂ) c) ≤ 7 :=
  rank_le ℂ (isUnit_iff_ne_zero.mpr (by norm_num))

end ClassifiedNilpotentLieAlgebras.R004211
