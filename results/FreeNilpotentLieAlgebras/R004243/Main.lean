import Mathlib.Basic.Complex.Basic
import Catalogue.FreeNilpotentLieAlgebras
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import OpenTanuki.Catalogue.IntTables

namespace FreeNilpotentLieAlgebras.R004243
open OpenTanuki Catalogue

theorem main  :
    6 ≤ OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.FreeNilpotentLieAlgebras.basis 2 4 ℂ) (Catalogue.FreeNilpotentLieAlgebras.basis 2 4 ℂ) (Catalogue.FreeNilpotentLieAlgebras.basis 2 4 ℂ) (Catalogue.freeNilpotentLieBracket 2 4 ℂ)) := by
  rw [Catalogue.freeNilpotentLieBracket, FreeNilpotentLieAlgebras.basis,
    coordinatePolynomialsIn_mul, StructAlg.structureTensor_basis]
  exact Tensor.le_totalComplexity_of_intWitnesses ℂ (FreeNilpotentLieAlgebras.tensor 2 4 ℤ) _
    (fun i j o => by simp [FreeNilpotentLieAlgebras.tensor, Function.comp_def])
    ![2, 3, 4, 5, 6, 7] ![0, 0, 1, 0, 0, 1] ![1, 2, 2, 3, 4, 4]
    (by decide +kernel) (by decide +kernel)

end FreeNilpotentLieAlgebras.R004243