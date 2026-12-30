import Catalogue.KaplanskyJordanSuperalgebraK3
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.KoszulCertificate
import Mathlib.Basic.Complex.Basic

/-! The multiplication of the Kaplansky superalgebra `K_3` has border rank five over `ℂ`. Five
products of linear forms compute it, and the degree-one Koszul flattening of twice its structure
tensor has full rank nine, so the border rank is at least five. -/

namespace KaplanskyJordanSuperalgebraK3.R004195
open OpenTanuki Catalogue

/-- Twice the structure constants of `K_3`. -/
def T2 : Tensor 3 3 3 ℤ :=
  ![![![2, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![![0, 1, 0], ![0, 0, 0], ![2, 0, 0]],
    ![![0, 0, 1], ![-2, 0, 0], ![0, 0, 0]]]

theorem T2_eq [Invertible (2 : ℂ)] :
    (fun i j o => (T2 i j o : ℂ)) =
      Tensor.mapThird ((2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ))
        (KaplanskyJordanSuperalgebraK3.tensor ℂ) := by
  funext i j o
  fin_cases i <;> fin_cases j <;> fin_cases o <;>
    simp [T2, Tensor.mapThird, KaplanskyJordanSuperalgebraK3.tensor, Fin.sum_univ_three,
      Matrix.smul_apply, Matrix.one_apply, invOf_eq_inv]

/-- Five products: `(x₀ + x₁)(y₀ + y₂)/2`, `(x₀ - x₁)(y₀ - y₂)`, `x₂ y₁`, `x₀ (y₁ - y₂)`,
`(x₂ - x₁) y₀`. -/
noncomputable def decomp [Invertible (2 : ℂ)] :
    Decomposition (KaplanskyJordanSuperalgebraK3.tensor ℂ) 5 where
  a := ![![1, 1, 0], ![1, -1, 0], ![0, 0, 1], ![1, 0, 0], ![0, -1, 1]]
  b := ![![1 / 2, 0, 1 / 2], ![1, 0, -1], ![0, 1, 0], ![0, 1, -1], ![1, 0, 0]]
  c := ![![1, 1 / 2, 1 / 2], ![1 / 2, -1 / 4, -1 / 4], ![-1, 0, 0], ![0, 1 / 2, 0], ![0, 0, 1 / 2]]
  coefficients i j o := by
    fin_cases i <;> fin_cases j <;> fin_cases o <;>
      simp [KaplanskyJordanSuperalgebraK3.tensor, Fin.sum_univ_five, invOf_eq_inv] <;> norm_num

theorem main [Invertible (2 : ℂ)] :
    OpenTanuki.bilinearBorderRank (Catalogue.kaplanskySuperalgebraMultiplication ℂ) = 5 := by
  refine (OpenTanuki.Phase1.bilinearBorderRank_structAlg _).trans ?_
  apply le_antisymm (borderRank_le_of_decomposition decomp)
  have h := le_borderRank_of_int_koszul ℂ T2 (fun i x => if i = x then 1 else 0)
    ![(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]
    ![((0, 1), 0), ((0, 1), 1), ((0, 1), 2), ((0, 2), 0), ((0, 2), 1), ((0, 2), 2), ((1, 2), 0),
      ((1, 2), 1), ((1, 2), 2)]
    ![![0, 0, 2, 0, 0, 0, 0, 0, 0], ![2, 0, 0, 0, -2, 0, 0, 0, 2], ![0, 0, 0, 0, 0, -4, 0, 0, 0],
      ![0, -2, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, -4, 0], ![2, 0, 0, 0, 2, 0, 0, 0, -2],
      ![-1, 0, 0, 0, -1, 0, 0, 0, -1], ![0, 4, 0, 0, 0, 0, -4, 0, 0],
      ![0, 0, 4, 4, 0, 0, 0, 0, 0]] 4 (by decide) (by norm_num)
  rw [T2_eq] at h
  have hr : borderRank (Tensor.mapThird ((2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ))
      (KaplanskyJordanSuperalgebraK3.tensor ℂ)) ≤ borderRank (KaplanskyJordanSuperalgebraK3.tensor ℂ) :=
    borderRank_le_iff.mpr ((borderRankLE_borderRank _).mapThird _)
  omega

end KaplanskyJordanSuperalgebraK3.R004195