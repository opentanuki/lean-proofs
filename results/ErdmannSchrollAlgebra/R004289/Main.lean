import Mathlib.Basic.Complex.Basic
import Catalogue.ErdmannSchrollAlgebra
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import OpenTanuki.Catalogue.Schoolbook

namespace ErdmannSchrollAlgebra.R004289
open OpenTanuki Catalogue

/-- The integer structure constants of the Erdmann-Schroll algebra. -/
def esZ : Tensor 11 11 11 ℤ :=
  fun i j k => if ErdmannSchrollAlgebra.product i j = some k then 1 else 0

theorem es_cast (i j k : Fin 11) : ErdmannSchrollAlgebra.tensor ℂ i j k = (esZ i j k : ℂ) := by
  simp only [ErdmannSchrollAlgebra.tensor, HopfQuiverLocal.relTensor, esZ]
  split_ifs <;> simp

theorem main  :
    OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.ErdmannSchrollAlgebra.basis ℂ) (Catalogue.ErdmannSchrollAlgebra.basis ℂ) (Catalogue.ErdmannSchrollAlgebra.basis ℂ) (Catalogue.erdmannSchrollMultiplication ℂ)) ≤ 55 := by
  rw [Catalogue.erdmannSchrollMultiplication, ErdmannSchrollAlgebra.basis,
    coordinatePolynomialsIn_mul, StructAlg.structureTensor_basis]
  exact (Tensor.totalComplexity_le_schoolbook esZ _ es_cast (by decide)).trans (by decide)

end ErdmannSchrollAlgebra.R004289