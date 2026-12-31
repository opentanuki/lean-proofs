import Catalogue.So3LieAlgebra
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Catalogue.SignedPattern
import Mathlib.Basic.Real.Basic

/-! The structure constants of `so(3)` are the Levi-Civita symbol, so each coordinate of the
bracket is a difference of two products of one coordinate of each factor, and nine operations
compute it. -/

namespace So3LieAlgebra.R010480
open OpenTanuki Catalogue

/-- The sign pattern of the Levi-Civita symbol. -/
def leviCivitaSigns (i j o : Fin 3) : Option Bool :=
  if (i, j, o) ∈ ([(0, 1, 2), (1, 2, 0), (2, 0, 1)] : List (Fin 3 × Fin 3 × Fin 3)) then some false
  else if (i, j, o) ∈ ([(0, 2, 1), (2, 1, 0), (1, 0, 2)] : List (Fin 3 × Fin 3 × Fin 3)) then
    some true
  else none

theorem tensor_eq (R : Type) [CommRing R] :
    So3LieAlgebra.tensor R = Tensor.ofSigns leviCivitaSigns := by
  funext i j o
  fin_cases i <;> fin_cases j <;> fin_cases o <;>
    simp [So3LieAlgebra.tensor, Tensor.ofSigns, leviCivitaSigns]

theorem main  :
    OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.So3LieAlgebra.basis ℝ) (Catalogue.So3LieAlgebra.basis ℝ) (Catalogue.So3LieAlgebra.basis ℝ) (Catalogue.so3LieBracket ℝ)) ≤ 9 := by
  change StraightLine.totalComplexity
    (structureTensor (So3LieAlgebra.basis ℝ)).bilinearPolynomial ≤ 9
  rw [show structureTensor (So3LieAlgebra.basis ℝ) = So3LieAlgebra.tensor ℝ from
    StructAlg.structureTensor_basis, tensor_eq]
  exact totalComplexity_ofSigns_le _ (by decide) _ (by decide)

end So3LieAlgebra.R010480