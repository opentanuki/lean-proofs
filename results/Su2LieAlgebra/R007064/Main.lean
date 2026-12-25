import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.Su2LieAlgebra

/-! Over every field, the bracket of `su(2)` has tensor rank at least `3`, the dimension of the Lie
algebra. Each basis element is the bracket of a pair of basis elements, so the brackets span the
algebra, and the corresponding square submatrix of the third flattening of the integer structure
constants is triangular with diagonal entries `±1`; `decide` checks the pattern over the integers. -/

namespace Su2LieAlgebra.R007064

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the bracket of `su(2)` has tensor rank at least `3`: every basis element
is a bracket of two basis elements, so the brackets span the algebra. -/
theorem main (F : Type*) [Field F] : 3 ≤ bilinearRank (su2LieBracket F) := by
  have h := le_tensorRank_of_int_third (So3LieAlgebra.tensor F) (So3LieAlgebra.tensor ℤ) (fun a b c => by simp only [So3LieAlgebra.tensor]; split_ifs <;> simp)
    ![2, 1, 0] ![(0, 1), (0, 2), (1, 2)] (by decide) (by decide)
  exact h.trans_eq (algebraRank_structAlg (So3LieAlgebra.tensor F)).symm

end Su2LieAlgebra.R007064
