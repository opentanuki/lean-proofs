import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.Se3LieAlgebra

/-! Over every field, the bracket of `se(3)` has tensor rank at least `6`, the dimension of the Lie
algebra. Each basis element is the bracket of a pair of basis elements, so the brackets span the
algebra, and the corresponding square submatrix of the third flattening of the integer structure
constants is triangular with diagonal entries `±1`; `decide` checks the pattern over the integers. -/

namespace Se3LieAlgebra.R007060

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the bracket of `se(3)` has tensor rank at least `6`: every basis element
is a bracket of two basis elements, so the brackets span the algebra. -/
theorem main (F : Type*) [Field F] : 6 ≤ bilinearRank (se3LieBracket F) := by
  have h := le_tensorRank_of_int_third (Se3LieAlgebra.tensor F) (Se3LieAlgebra.tensor ℤ) (fun a b c => by rw [Se3LieAlgebra.tensor_cast, one_mul]; rfl)
    ![2, 1, 5, 4, 0, 3] ![(0, 1), (0, 2), (0, 4), (0, 5), (1, 2), (1, 5)] (by decide) (by decide)
  exact h.trans_eq (algebraRank_structAlg (Se3LieAlgebra.tensor F)).symm

end Se3LieAlgebra.R007060
