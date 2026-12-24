import Catalogue.NaturalMaps.JordanDeterminants

/-! Checks of the determinants of the special Jordan algebras of matrices against their records,
with values computed by hand: the determinant of the element of `M_2(ℚ)^+` with coordinates
`1, 2, 3, 4` (the matrix `[[1, 2], [3, 4]]`) is `-2`, and the determinant of the element of
`T_3(ℚ)^+` with coordinates `1, …, 6` in the positions `(1,1), (1,2), (1,3), (2,2), (2,3), (3,3)` is
the product `1 · 4 · 6 = 24` of its diagonal coordinates. -/

namespace Catalogue.Tests.JordanDeterminants

open Catalogue OpenTanuki MvPolynomial Module

/-- The scalar `2` is invertible in `ℚ`. -/
local instance : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero

/-- The determinant of the element of `M_2(ℚ)^+` with coordinates `1, 2, 3, 4` is
`1 · 4 - 2 · 3 = -2`. -/
example : eval (fun a : Fin (2 * 2) => ((a : ℕ) + 1 : ℚ)) (matrixJordanDeterminant 2 ℚ 0) = -2 := by
  simp only [matrixJordanDeterminant, Matrix.det_fin_two]
  simp [finProdFinEquiv]
  norm_num

/-- The determinant of the element of `T_3(ℚ)^+` with coordinates `1, …, 6` is
`1 · 4 · 6 = 24`. -/
example : eval (fun a : Fin (3 * (3 + 1) / 2) => ((a : ℕ) + 1 : ℚ))
    (triangularJordanDeterminant 3 ℚ 0) = 24 := by
  have hp : JordanAlgebrasUpperTriangularMatrices.positions 3 =
      [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)] := by decide
  have h : (fun i j : Fin 3 => ∑ a : Fin (3 * (3 + 1) / 2),
      if (JordanAlgebrasUpperTriangularMatrices.positions 3).getD a (0, 0) = ((i : ℕ), (j : ℕ))
      then ((a : ℕ) + 1 : ℚ) else 0) = fun i j => !![1, 2, 3; 0, 4, 5; 0, 0, 6] i j := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_succ, hp] <;> norm_num
  rw [triangularJordanDeterminant, RingHom.map_det]
  have h2 : (eval fun a : Fin (3 * (3 + 1) / 2) => ((a : ℕ) + 1 : ℚ)).mapMatrix
      (Matrix.of fun i j : Fin 3 => ∑ a : Fin (3 * (3 + 1) / 2),
        if (JordanAlgebrasUpperTriangularMatrices.positions 3).getD a (0, 0) = ((i : ℕ), (j : ℕ))
        then X a else 0) = !![1, 2, 3; 0, 4, 5; 0, 0, 6] := by
    ext i j
    have := congrFun (congrFun h i) j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_sum] at this ⊢
    rw [← this]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  rw [h2, Matrix.det_fin_three]
  norm_num

end Catalogue.Tests.JordanDeterminants
