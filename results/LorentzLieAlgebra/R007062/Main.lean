import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.LorentzLieAlgebra

/-! Over every field, the bracket of the Lorentz algebra `so(3,1)` has tensor rank at least `6`, the
dimension of the Lie algebra. Each basis element is the bracket of a pair of basis elements, so the
brackets span the algebra, and the corresponding square submatrix of the third flattening of the
integer structure constants is triangular with diagonal entries `±1`; `decide` checks the pattern
over the integers. -/

namespace LorentzLieAlgebra.R007062

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the bracket of the Lorentz algebra `so(3, 1)` has tensor rank at least
`6`: every basis element is a bracket of two basis elements, so the brackets span the algebra. -/
theorem main (F : Type*) [Field F] : 6 ≤ bilinearRank (lorentzLieBracket F) := by
  have h := le_tensorRank_of_int_third (LorentzLieAlgebra.tensor F) (LorentzLieAlgebra.tensor ℤ) (fun a b c => by rw [LorentzLieAlgebra.tensor_cast, one_mul]; rfl)
    ![2, 1, 5, 4, 0, 3] ![(0, 1), (0, 2), (0, 4), (0, 5), (1, 2), (1, 5)] (by decide) (by decide)
  exact h.trans_eq (algebraRank_structAlg (LorentzLieAlgebra.tensor F)).symm

end LorentzLieAlgebra.R007062
