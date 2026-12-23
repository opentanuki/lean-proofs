import OpenTanuki.Catalogue.UpperTriangularCertificates
import OpenTanuki.Catalogue.KoszulRestriction
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, multiplication of upper triangular `3 × 3` matrices has border rank
at least eight. Restricting the first factor to the identity, a diagonal matrix with distinct
entries, and the superdiagonal shift gives a degree-one Koszul flattening of rank 15. -/

namespace UpperTriangularMatrixAlgebras.R003435

open OpenTanuki

/-- The rows of the identity, the diagonal matrix `diag(0, 1, …, 2)`, and the superdiagonal shift. -/
def P : Matrix (Fin 3) (Fin 6) ℤ :=
  !![1, 0, 0, 1, 0, 1;
    0, 0, 0, 1, 0, 2;
    0, 1, 0, 0, 1, 0]

/-- The restriction of the first mode to these three matrices. -/
def restricted : Tensor 3 6 6 ℤ :=
  ![![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]],
    ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 2]],
    ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0]]]

/-- A square submatrix of size 15 of the Koszul flattening of the restriction, with a scaled inverse. -/
theorem koszul_minor : (Tensor.koszulFirst restricted).submatrix
    ![(1, 0), (1, 1), (1, 2), (0, 3), (0, 4), (0, 5), (2, 0), (1, 3), (1, 4), (2, 3), (1, 5), (2, 5), (2, 1), (2, 2), (2, 4)]
    ![((0, 1), 0), ((0, 1), 1), ((0, 1), 2), ((0, 1), 3), ((0, 1), 4), ((0, 1), 5), ((0, 2), 0), ((0, 2), 1), ((0, 2), 2), ((0, 2), 3), ((0, 2), 4), ((0, 2), 5), ((1, 2), 1), ((1, 2), 2), ((1, 2), 4)] *
    !![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1;
    0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -2, 0, 0, 0, -2;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 1] = 1 • 1 := by
  decide +kernel

/-- Over the complex numbers, the border rank is at least eight. -/
theorem le_borderRank : 8 ≤ borderRank (Tensor.upperTriangularMul (R := ℂ) 3) := by
  have h := le_borderRank_of_restricted_koszul (F := ℂ) (Tensor.upperTriangularMul (R := ℤ) 3) P restricted
    (by decide +kernel) _ _ _ _ koszul_minor (by norm_num)
  rw [← Tensor.upperTriangularMul_eq_cast] at h
  omega

/-- Over the complex numbers, the border rank is at least eight. -/
theorem main : 8 ≤ borderRank (Tensor.upperTriangularMul (R := ℂ) 3) :=
  le_borderRank

end UpperTriangularMatrixAlgebras.R003435
