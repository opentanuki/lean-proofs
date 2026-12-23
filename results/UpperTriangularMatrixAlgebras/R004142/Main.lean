import OpenTanuki.Catalogue.UpperTriangularCertificates
import OpenTanuki.Catalogue.KoszulRestriction
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, multiplication of upper triangular `2 × 2` matrices has border rank
four. The 4 products `x₁₁y₁₁`, `x₁₁y₁₂`, `x₁₂y₂₂`, `x₂₂y₂₂` give the upper bound. Restricting the
first factor to the identity, a diagonal matrix with distinct entries, and the superdiagonal shift
gives a degree-one Koszul flattening of rank 7, so the border rank is at least four. -/

namespace UpperTriangularMatrixAlgebras.R004142

open OpenTanuki SparseDecomposition

/-- One term for each product of an entry of the first factor and an entry of the second. -/
def terms : List (Term 3 3 3 ℤ) :=
  [⟨[(0, 1)], [(0, 1)], [(0, 1)]⟩, ⟨[(0, 1)], [(1, 1)], [(1, 1)]⟩, ⟨[(1, 1)], [(2, 1)], [(1, 1)]⟩, ⟨[(2, 1)], [(2, 1)], [(2, 1)]⟩]

/-- The sparse checker accepts the terms. -/
theorem checked : check terms (StructuredMatMul.denseSlices fun i j o =>
    1 * Tensor.upperTriangularMul (R := ℤ) 2 i j o) = true := by
  decide +kernel

/-- The rows of the identity, the diagonal matrix `diag(0, 1, …, 1)`, and the superdiagonal shift. -/
def P : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 0, 1;
    0, 0, 1;
    0, 1, 0]

/-- The restriction of the first mode to these three matrices. -/
def restricted : Tensor 3 3 3 ℤ :=
  ![![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 1]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 1, 0]]]

/-- A square submatrix of size 7 of the Koszul flattening of the restriction, with a scaled inverse. -/
theorem koszul_minor : (Tensor.koszulFirst restricted).submatrix
    ![(1, 0), (1, 1), (0, 2), (2, 0), (1, 2), (2, 2), (2, 1)]
    ![((0, 1), 0), ((0, 1), 1), ((0, 1), 2), ((0, 2), 0), ((0, 2), 1), ((0, 2), 2), ((1, 2), 1)] *
    !![-1, 0, 0, 0, 0, 0, 0;
    0, -1, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 1;
    0, 0, 0, -1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, -1;
    0, 0, 0, 0, 0, -1, 0;
    0, 0, 1, 0, 1, 0, 1] = 1 • 1 := by
  decide +kernel

/-- Over the complex numbers, the border rank is at least four. -/
theorem le_borderRank : 4 ≤ borderRank (Tensor.upperTriangularMul (R := ℂ) 2) := by
  have h := le_borderRank_of_restricted_koszul (F := ℂ) (Tensor.upperTriangularMul (R := ℤ) 2) P restricted
    (by decide +kernel) _ _ _ _ koszul_minor (by norm_num)
  rw [← Tensor.upperTriangularMul_eq_cast] at h
  omega

/-- Over the complex numbers, the border rank is four. -/
theorem main : borderRank (Tensor.upperTriangularMul (R := ℂ) 2) = 4 := by
  refine le_antisymm ((borderRank_le_tensorRank _).trans ?_) le_borderRank
  have h := StructuredMatMul.tensorRank_le_of_check _ 1 terms checked ℂ
    (by simp only [Int.cast_one, isUnit_one])
  rw [Tensor.upperTriangularMul_eq_cast]
  exact h

end UpperTriangularMatrixAlgebras.R004142
