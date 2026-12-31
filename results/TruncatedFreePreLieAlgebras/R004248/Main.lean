import Mathlib.Basic.Complex.Basic
import Catalogue.TruncatedFreePreLieAlgebras
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import OpenTanuki.Catalogue.IntCertificates

namespace TruncatedFreePreLieAlgebras.R004248
open OpenTanuki Catalogue

theorem preLie_len : (TruncatedFreePreLieAlgebras.basisTrees 4).length = 8 := by decide +kernel

/-- An index of a basis tree with at most four vertices. -/
def preLieIdx (k : Fin 8) : Fin (TruncatedFreePreLieAlgebras.basisTrees 4).length :=
  Fin.cast preLie_len.symm k

theorem main  :
    7 ≤ OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.TruncatedFreePreLieAlgebras.basis 4 ℂ) (Catalogue.TruncatedFreePreLieAlgebras.basis 4 ℂ) (Catalogue.TruncatedFreePreLieAlgebras.basis 4 ℂ) (Catalogue.truncatedPreLieGrafting 4 ℂ)) := by
  rw [Catalogue.truncatedPreLieGrafting, TruncatedFreePreLieAlgebras.basis,
    coordinatePolynomialsIn_mul, StructAlg.structureTensor_basis]
  exact Tensor.le_totalComplexity_of_linearIndependent _
    (fun a => preLieIdx (![1, 2, 3, 4, 5, 6, 7] a))
    (Tensor.linearIndependent_of_intCertificate ℂ (TruncatedFreePreLieAlgebras.tensor 4 ℤ) _
      (fun i j o => by simp [TruncatedFreePreLieAlgebras.tensor])
      (fun a => preLieIdx (![1, 2, 3, 4, 5, 6, 7] a))
      (fun a => preLieIdx (![0, 1, 0, 2, 3, 1, 0] a))
      (fun a => preLieIdx (![0, 0, 1, 0, 0, 1, 3] a))
      !![1, 0, 0, 0, 0, 0, 0; 0, 1, -1, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 1, 0, -1, 2;
        0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 1, -2; 0, 0, 0, 0, 0, 0, 1] 1 (by simp)
      (by decide +kernel))

end TruncatedFreePreLieAlgebras.R004248