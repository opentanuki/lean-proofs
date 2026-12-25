import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.ZinbielAlgebraZ43

/-! Over every field, multiplication in the Zinbiel algebra `Z^4_3` has tensor rank at least `3`.
the products `e_1 e_2 = e_3`, `e_2 e_1 = -e_3`, and `e_1 e_3 = e_4` show that right multiplication
by `e_2`, `e_1`, `e_3` gives linearly independent maps. The corresponding square submatrix of the
second flattening of the integer structure constants is triangular with diagonal entries `1`, which
`decide` checks. -/

namespace ZinbielAlgebraZ43.R007072

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, multiplication in `Z^4_3` has tensor rank at least `3`: the products `e_1
e_2 = e_3`, `e_2 e_1 = -e_3`, and `e_1 e_3 = e_4` show that right multiplication by `e_2`, `e_1`,
`e_3` gives linearly independent maps. -/
theorem main (F : Type*) [Field F] : 3 ≤ bilinearRank (zinbielZ43Multiplication F) := by
  have h := le_tensorRank_of_int_second (ZinbielAlgebraZ43.tensor F) (ZinbielAlgebraZ43.tensor ℤ) (fun a b c => by simp only [ZinbielAlgebraZ43.tensor]; split_ifs <;> simp)
    ![1, 0, 2] ![(2, 0), (2, 1), (3, 0)] (by decide) (by decide)
  exact h.trans_eq (algebraRank_structAlg (ZinbielAlgebraZ43.tensor F)).symm

end ZinbielAlgebraZ43.R007072
