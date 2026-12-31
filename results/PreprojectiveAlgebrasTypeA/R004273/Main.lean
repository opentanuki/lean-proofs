import Catalogue.PreprojectiveAlgebrasTypeA
import OpenTanuki.Bilinear.Quantities
import Mathlib.Basic.Complex.Basic
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.Hessian

namespace PreprojectiveAlgebrasTypeA.R004273
open OpenTanuki Catalogue

/-- The integer structure constants of `Π(A_3)`: `1` when the class of paths `c` is the product of
the classes `a` and `b`. -/
def ppTable : Tensor 10 10 10 ℤ := fun a b c =>
  if PreprojectiveAlgebrasTypeA.IsProduct (PreprojectiveAlgebrasTypeA.indexEquiv 3 a)
    (PreprojectiveAlgebrasTypeA.indexEquiv 3 b) (PreprojectiveAlgebrasTypeA.indexEquiv 3 c)
  then 1 else 0

theorem tensor_cast : (PreprojectiveAlgebrasTypeA.tensor 3 ℂ : Tensor 10 10 10 ℂ) =
    fun a b c => ((ppTable a b c : ℤ) : ℂ) := by
  funext a b c
  simp only [PreprojectiveAlgebrasTypeA.tensor, HopfQuiverLocal.numbered,
    HopfQuiverLocal.relTensor, ppTable]
  split_ifs <;> simp


theorem main  :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.preprojectiveTypeAMultiplication 3 ℂ)) ≤ 21 := by
  have hb : StraightLine.quadraticComplexity
      (bilinearPolynomials (preprojectiveTypeAMultiplication 3 ℂ)) =
      StraightLine.quadraticComplexity (PreprojectiveAlgebrasTypeA.tensor 3 ℂ).bilinearPolynomial :=
    Phase1.quadraticComplexity_bilinearPolynomials_structAlg _
  rw [hb]
  show StraightLine.quadraticComplexity (Tensor.bilinearPolynomial
    (PreprojectiveAlgebrasTypeA.tensor 3 ℂ : Tensor 10 10 10 ℂ)) ≤ 21
  rw [tensor_cast]
  exact (Tensor.quadraticComplexity_le_tensorRank _).trans
    ((Tensor.tensorRank_le_card_support ppTable _ (fun i j o h => by simp [h])).trans (by decide))

end PreprojectiveAlgebrasTypeA.R004273