import OpenTanuki.Catalogue.StructureConstants
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, multiplication in the two-dimensional algebra with `e₁e₁ = e₁`, `e₁e₂ = e₂`, and the other basis products zero has tensor rank two. One term for each nonzero
product of basis elements gives the upper bound, and the second flattening has an identity minor of size two. -/

namespace AlgebrasWithStructureConstants.R003357

open OpenTanuki SparseDecomposition

/-- The structure constants with `e₁e₁ = e₁`, `e₁e₂ = e₂`, and the other basis products zero. -/
def c : Fin 2 → Fin 2 → Fin 2 → ℤ :=
  ![![![1, 0], ![0, 1]], ![![0, 0], ![0, 0]]]

/-- The terms `e₁ ⊗ e₁ ⊗ e₁` and `e₁ ⊗ e₂ ⊗ e₂`. -/
def terms : List (Term 2 2 2 ℤ) :=
  [⟨[(0, 1)], [(0, 1)], [(0, 1)]⟩, ⟨[(0, 1)], [(1, 1)], [(1, 1)]⟩]

/-- The sparse checker accepts the terms. -/
theorem checked : check terms
    (StructuredMatMul.denseSlices fun i j o => 1 * Tensor.structureConstants (R := ℤ) c i j o) = true := by
  decide +kernel

/-- Over every commutative ring, the tensor rank is at most two. -/
theorem rank_le (S : Type*) [CommRing S] : tensorRank (Tensor.structureConstants (R := S) c) ≤ 2 :=
  Tensor.tensorRank_structureConstants_le_of_check c 1 terms checked S
    (by simp only [Int.cast_one, isUnit_one])

/-- Over the complex numbers, the border rank is at least two. -/
theorem le_borderRank : 2 ≤ borderRank (Tensor.structureConstants (R := ℂ) c) := by
  have h := Tensor.le_borderRank_structureConstants (F := ℂ) c NaturalFlattening.flatSecond ![0, 1]
    ![(0, 0), (1, 0)] 1 1 (by decide +kernel) (by simp only [Int.cast_one, ne_eq, one_ne_zero, not_false_eq_true])
  rwa [one_mul] at h

/-- Over the complex numbers, the tensor rank is two. -/
theorem main : tensorRank (Tensor.structureConstants (R := ℂ) c) = 2 :=
  le_antisymm (rank_le ℂ) (le_borderRank.trans (borderRank_le_tensorRank _))

end AlgebrasWithStructureConstants.R003357
