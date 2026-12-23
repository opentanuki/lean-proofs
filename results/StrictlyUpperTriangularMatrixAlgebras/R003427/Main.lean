import OpenTanuki.Catalogue.StructureConstants
import OpenTanuki.Catalogue.KoszulRestriction
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, multiplication of strictly upper triangular `4 × 4` matrices has
tensor rank four. The four products `x₁₂y₂₃`, `x₁₂y₂₄`, `x₁₃y₃₄`, `x₂₃y₃₄` compute it, and
restricting the first factor to the matrix units `E₁₂`, `E₁₃`, and `E₂₃` gives a
degree-one Koszul flattening of rank seven, so even the border rank is at least four. -/

namespace StrictlyUpperTriangularMatrixAlgebras.R003427

open OpenTanuki SparseDecomposition

/-- The nonzero products `E_ij E_jk = E_ik` of basis matrices, in the basis of the matrix units
`E_ij` with `i < j` ordered by rows, each listed as the indices of the two factors, the index of
the product, and its coefficient. -/
def products : List (ℕ × ℕ × ℕ × ℤ) :=
  [(0, 3, 1, 1), (0, 4, 2, 1), (1, 5, 2, 1), (3, 5, 4, 1)]

/-- The structure constants of strictly upper triangular `4 × 4` matrices. -/
def c : Fin 6 → Fin 6 → Fin 6 → ℤ := fun i j k =>
  ((products.filter fun p => p.1 = i.val ∧ p.2.1 = j.val ∧ p.2.2.1 = k.val).map
    fun p => p.2.2.2).sum

/-- One term for each nonzero product of basis matrices. -/
def terms : List (Term 6 6 6 ℤ) :=
  [⟨[(0, 1)], [(3, 1)], [(1, 1)]⟩, ⟨[(0, 1)], [(4, 1)], [(2, 1)]⟩, ⟨[(1, 1)], [(5, 1)], [(2, 1)]⟩, ⟨[(3, 1)], [(5, 1)], [(4, 1)]⟩]

/-- The sparse checker accepts the terms. -/
theorem checked : check terms
    (StructuredMatMul.denseSlices fun i j o => 1 * Tensor.structureConstants (R := ℤ) c i j o) = true := by
  decide +kernel

/-- Over every commutative ring, the tensor rank is at most four. -/
theorem rank_le (S : Type*) [CommRing S] : tensorRank (Tensor.structureConstants (R := S) c) ≤ 4 :=
  Tensor.tensorRank_structureConstants_le_of_check c 1 terms checked S
    (by simp only [Int.cast_one, isUnit_one])

/-- The rows of the matrix units `E₂₃`, `E₁₃`, and `E₁₂`. -/
def P : Matrix (Fin 3) (Fin 6) ℤ :=
  !![0, 0, 0, 1, 0, 0;
    0, 1, 0, 0, 0, 0;
    1, 0, 0, 0, 0, 0]

/-- The restriction of the first mode to `E₂₃`, `E₁₃`, and `E₁₂`. -/
def restricted : Tensor 3 6 6 ℤ :=
  ![![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0]],
    ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0]]]

/-- A square submatrix of size seven of the Koszul flattening of the restriction, with a scaled
inverse. -/
theorem koszul_minor : (Tensor.koszulFirst restricted).submatrix
    ![(0, 5), (1, 5), (0, 3), (0, 4), (2, 5), (1, 3), (1, 4)]
    ![((0, 1), 2), ((0, 1), 4), ((0, 2), 1), ((0, 2), 2), ((0, 2), 4), ((1, 2), 1), ((1, 2), 2)] *
    !![1, 0, 0, 0, 0, 0, 0;
    0, -1, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, -1, 0, -1;
    0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 1] = 1 • 1 := by
  decide +kernel

/-- Over the complex numbers, the border rank is at least four. -/
theorem le_borderRank : 4 ≤ borderRank (Tensor.structureConstants (R := ℂ) c) := by
  have h := le_borderRank_of_restricted_koszul (F := ℂ) (fun i j o => c i j o) P restricted
    (by decide +kernel) _ _ _ _ koszul_minor (by norm_num)
  change 7 ≤ (3 - 1) * borderRank (Tensor.structureConstants (R := ℂ) c) at h
  omega

/-- Over the complex numbers, the tensor rank is four. -/
theorem main : tensorRank (Tensor.structureConstants (R := ℂ) c) = 4 :=
  le_antisymm (rank_le ℂ) (le_borderRank.trans (borderRank_le_tensorRank _))

end StrictlyUpperTriangularMatrixAlgebras.R003427
