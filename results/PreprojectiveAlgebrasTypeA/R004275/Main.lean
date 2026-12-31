import Mathlib.Basic.Complex.Basic
import Catalogue.PreprojectiveAlgebrasTypeA
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import OpenTanuki.Catalogue.Schoolbook

namespace PreprojectiveAlgebrasTypeA.R004275
open OpenTanuki Catalogue

/-- The integer structure constants of `Π(A_n)`. -/
def ppZ (n : ℕ) : Tensor (n * (n + 1) * (n + 2) / 6) (n * (n + 1) * (n + 2) / 6)
    (n * (n + 1) * (n + 2) / 6) ℤ :=
  HopfQuiverLocal.numbered (PreprojectiveAlgebrasTypeA.indexEquiv n)
    (HopfQuiverLocal.relTensor PreprojectiveAlgebrasTypeA.IsProduct fun _ _ => 1)

theorem pp_cast (n : ℕ) (i j k) :
    PreprojectiveAlgebrasTypeA.tensor n ℂ i j k = (ppZ n i j k : ℂ) := by
  simp only [PreprojectiveAlgebrasTypeA.tensor, HopfQuiverLocal.numbered,
    HopfQuiverLocal.relTensor, ppZ]
  split_ifs <;> simp

theorem main  :
    OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.PreprojectiveAlgebrasTypeA.basis 3 ℂ) (Catalogue.PreprojectiveAlgebrasTypeA.basis 3 ℂ) (Catalogue.PreprojectiveAlgebrasTypeA.basis 3 ℂ) (Catalogue.preprojectiveTypeAMultiplication 3 ℂ)) ≤ 32 := by
  rw [Catalogue.preprojectiveTypeAMultiplication, PreprojectiveAlgebrasTypeA.basis,
    coordinatePolynomialsIn_mul, StructAlg.structureTensor_basis]
  exact (Tensor.totalComplexity_le_schoolbook (ppZ 3) _ (pp_cast 3) (by decide +kernel)).trans
    (by decide +kernel)

end PreprojectiveAlgebrasTypeA.R004275