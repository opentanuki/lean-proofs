import OpenTanuki.Catalogue.StructureConstants
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic

/-! Over the real numbers, the bracket of `𝔰𝔬₃` in the basis of the matrices `A₁₂ = E₁₂ − E₂₁`, `A₁₃ = E₁₃ − E₃₁`, `A₂₃ = E₂₃ − E₃₂` has tensor rank
five. Five products of sums and differences of coordinates compute it over every field in which
two is a unit, and the degree-one Koszul flattening has rank nine over every field of
characteristic zero. -/

namespace OrthogonalLieAlgebras.R004480

open OpenTanuki SparseDecomposition

/-- The basis of the matrices `A₁₂ = E₁₂ − E₂₁`, `A₁₃ = E₁₃ − E₃₁`, `A₂₃ = E₂₃ − E₃₂`. -/
def basis : Fin 3 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![!![0, 1, 0; -1, 0, 0; 0, 0, 0], !![0, 0, 1; 0, 0, 0; -1, 0, 0], !![0, 0, 0; 0, 0, 1; 0, -1, 0]]

/-- The structure constants of the bracket of `𝔰𝔬₃` in this basis. -/
def c : Fin 3 → Fin 3 → Fin 3 → ℤ :=
  ![![![0, 0, 0], ![0, 0, -1], ![0, 1, 0]], ![![0, 0, 1], ![0, 0, 0], ![-1, 0, 0]], ![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]]]

/-- The constants give the commutator of every pair of basis matrices. -/
theorem bracket_basis (i j : Fin 3) :
    basis i * basis j - basis j * basis i = ∑ k, c i j k • basis k := by
  revert i j
  decide +kernel

/-- Five terms of a decomposition of 2 times the tensor. -/
def terms : List (Term 3 3 3 ℤ) := [
  ⟨[(0, 1), (1, -1)], [(0, 1), (1, 1)], [(0, -1), (2, -1)]⟩,
  ⟨[(0, 1), (1, 1)], [(0, 1), (1, -1)], [(0, -1), (2, 1)]⟩,
  ⟨[(0, 1), (2, -1)], [(0, 1), (2, 1)], [(0, 1), (1, 1)]⟩,
  ⟨[(0, 1), (2, 1)], [(0, 1), (2, -1)], [(0, 1), (1, -1)]⟩,
  ⟨[(1, 1), (2, -1)], [(1, 1), (2, 1)], [(0, -2)]⟩]

/-- The sparse checker accepts the terms. -/
theorem checked : check terms
    (StructuredMatMul.denseSlices fun i j o => 2 * Tensor.structureConstants (R := ℤ) c i j o) = true := by
  decide +kernel

/-- Over every commutative ring in which 2 is a unit, the tensor rank is at most five. -/
theorem rank_le (S : Type*) [CommRing S] (hD : IsUnit (2 : S)) :
    tensorRank (Tensor.structureConstants (R := S) c) ≤ 5 :=
  Tensor.tensorRank_structureConstants_le_of_check c 2 terms checked S (by exact_mod_cast hD)

/-- Over every field of characteristic zero, the border rank is at least five. -/
theorem le_borderRank (F : Type) [Field F] [CharZero F] :
    5 ≤ borderRank (Tensor.structureConstants (R := F) c) := by
  have h := Tensor.le_borderRank_structureConstants (F := F) c NaturalFlattening.koszulFirst
    ![(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]
    ![((0, 1), 0), ((0, 1), 1), ((0, 1), 2), ((0, 2), 0), ((0, 2), 1), ((0, 2), 2), ((1, 2), 0), ((1, 2), 1), ((1, 2), 2)]
    !![0, 0, -2, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, -2, 0, 0, 0; 1, 0, 0, 0, 1, 0, 0, 0, -1; 0, 2, 0, 0, 0, 0, 0, 0, 0; -1, 0, 0, 0, 1, 0, 0, 0, -1; 0, 0, 0, 0, 0, 0, 0, 2, 0; -1, 0, 0, 0, 1, 0, 0, 0, 1; 0, 0, 0, -2, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, -2, 0, 0]
    2 (by decide +kernel) (by norm_num)
  omega

/-- Over the real numbers, the tensor rank is five. -/
theorem main : tensorRank (Tensor.structureConstants (R := ℝ) c) = 5 :=
  le_antisymm (rank_le ℝ (isUnit_iff_ne_zero.mpr (by norm_num)))
    ((le_borderRank ℝ).trans (borderRank_le_tensorRank _))

end OrthogonalLieAlgebras.R004480
