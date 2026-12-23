import OpenTanuki.Catalogue.StructureConstants
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, multiplication in the nilpotent algebra `NA⁵₁₀(1,2)` with `e₁e₂ = e₂e₁ = e₃e₄ = e₅`, `e₄e₃ = 2e₅`, and the other basis products zero has tensor rank four. One term for each nonzero
product of basis elements gives the upper bound, and a minor of size four of the first flattening is `diag(1, 1, 1, 2)`. -/

namespace AlgebrasWithStructureConstants.R004031

open OpenTanuki SparseDecomposition

/-- The structure constants with `e₁e₂ = e₂e₁ = e₃e₄ = e₅`, `e₄e₃ = 2e₅`, and the other basis products zero. -/
def c : Fin 5 → Fin 5 → Fin 5 → ℤ :=
  fun i j k => if k = 4 then ![![0, 1, 0, 0, 0], ![1, 0, 0, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 2, 0, 0],
    ![0, 0, 0, 0, 0]] i j else 0

/-- One term for each nonzero product of basis elements. -/
def terms : List (Term 5 5 5 ℤ) :=
  [⟨[(0, 1)], [(1, 1)], [(4, 1)]⟩, ⟨[(1, 1)], [(0, 1)], [(4, 1)]⟩, ⟨[(2, 1)], [(3, 1)], [(4, 1)]⟩,
  ⟨[(3, 1)], [(2, 1)], [(4, 2)]⟩]

/-- The sparse checker accepts the terms. -/
theorem checked : check terms
    (StructuredMatMul.denseSlices fun i j o => 1 * Tensor.structureConstants (R := ℤ) c i j o) = true := by
  decide +kernel

/-- Over every commutative ring, the tensor rank is at most four. -/
theorem rank_le (S : Type*) [CommRing S] : tensorRank (Tensor.structureConstants (R := S) c) ≤ 4 :=
  Tensor.tensorRank_structureConstants_le_of_check c 1 terms checked S
    (by simp only [Int.cast_one, isUnit_one])

/-- Over the complex numbers, the border rank is at least four. -/
theorem le_borderRank : 4 ≤ borderRank (Tensor.structureConstants (R := ℂ) c) := by
  have h := Tensor.le_borderRank_structureConstants (F := ℂ) c NaturalFlattening.flatFirst ![0, 1, 2, 3]
    ![(1, 4), (0, 4), (3, 4), (2, 4)] !![2, 0, 0, 0; 0, 2, 0, 0; 0, 0, 2, 0; 0, 0, 0, 1] 2 (by decide +kernel) (by norm_num)
  rwa [one_mul] at h

/-- Over the complex numbers, the tensor rank is four. -/
theorem main : tensorRank (Tensor.structureConstants (R := ℂ) c) = 4 :=
  le_antisymm (rank_le ℂ) (le_borderRank.trans (borderRank_le_tensorRank _))

end AlgebrasWithStructureConstants.R004031
