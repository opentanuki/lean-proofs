import Catalogue.KaplanskyJordanSuperalgebraK3
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import Mathlib.Basic.Complex.Basic

namespace KaplanskyJordanSuperalgebraK3.R004197
open OpenTanuki Catalogue

/-- A decomposition of the multiplication of `K_3` with five terms. -/
noncomputable def kaplanskyDecomposition [Invertible (2 : ℂ)] :
    Decomposition (KaplanskyJordanSuperalgebraK3.tensor ℂ) 5 where
  a := ![![1, 1, 0], ![1, -1, 0], ![0, 0, 1], ![1, 0, 0], ![0, -1, 1]]
  b := ![![2⁻¹, 0, 2⁻¹], ![1, 0, -1], ![0, 1, 0], ![0, 1, -1], ![1, 0, 0]]
  c := ![![1, 2⁻¹, 2⁻¹], ![2⁻¹, -4⁻¹, -4⁻¹], ![-1, 0, 0], ![0, 2⁻¹, 0], ![0, 0, 2⁻¹]]
  coefficients i j o := by
    fin_cases i <;> fin_cases j <;> fin_cases o <;>
      simp [KaplanskyJordanSuperalgebraK3.tensor, Fin.sum_univ_five, invOf_eq_inv] <;> norm_num


theorem main [Invertible (2 : ℂ)] :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.kaplanskySuperalgebraMultiplication ℂ)) ≤ 5 := by
  have hb : StraightLine.quadraticComplexity
      (bilinearPolynomials (kaplanskySuperalgebraMultiplication ℂ)) =
      StraightLine.quadraticComplexity (KaplanskyJordanSuperalgebraK3.tensor ℂ).bilinearPolynomial :=
    Phase1.quadraticComplexity_bilinearPolynomials_structAlg _
  rw [hb]
  exact (Tensor.quadraticComplexity_le_tensorRank _).trans (tensorRank_le kaplanskyDecomposition)

end KaplanskyJordanSuperalgebraK3.R004197