import Catalogue.ZinbielAlgebraZ43
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.IntegerCertificate
import Mathlib.Basic.Complex.Basic

namespace ZinbielAlgebraZ43.R004695
open OpenTanuki Catalogue

/-- The structure constants over `ℂ` are the casts of the integer ones. -/
theorem tensor_cast :
    ZinbielAlgebraZ43.tensor ℂ = fun i j o => ((ZinbielAlgebraZ43.tensor ℤ i j o : ℤ) : ℂ) := by
  funext i j o
  simp only [ZinbielAlgebraZ43.tensor]
  split_ifs <;> simp

/-- Three products `(x₁ + x₂) y₂`, `x₂ (y₁ + y₂)`, `x₁ (y₃ - y₂)` give the product. -/
def decomp : Decomposition (ZinbielAlgebraZ43.tensor ℂ) 3 where
  a := ![![1, 1, 0, 0], ![0, 1, 0, 0], ![1, 0, 0, 0]]
  b := ![![0, 1, 0, 0], ![1, 1, 0, 0], ![0, -1, 1, 0]]
  c := ![![0, 0, 1, 1], ![0, 0, -1, 0], ![0, 0, 0, 1]]
  coefficients i j o := by
    fin_cases i <;> fin_cases j <;> fin_cases o <;>
      simp [ZinbielAlgebraZ43.tensor, Fin.sum_univ_three]

theorem main  :
    OpenTanuki.bilinearBorderRank (Catalogue.zinbielZ43Multiplication ℂ) = 3 := by
  refine (OpenTanuki.Phase1.bilinearBorderRank_structAlg _).trans ?_
  apply le_antisymm (borderRank_le_of_decomposition decomp)
  rw [tensor_cast]
  exact le_borderRank_of_int_second ℂ (ZinbielAlgebraZ43.tensor ℤ) ![1, 0, 2]
    ![(2, 0), (2, 1), (3, 0)] ![![1, 0, 0], ![0, -1, 0], ![0, 0, 1]] 1 (by decide) (by simp)

end ZinbielAlgebraZ43.R004695