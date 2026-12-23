import OpenTanuki.Catalogue.GroupTables
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, multiplication in the group algebra of the symmetric group `S₃`, in
the group basis with any labelling, has border rank at least 8. A Koszul flattening of a restriction
to three linear forms has a 15 × 15 submatrix with an integer inverse up to the factor 1. -/

namespace GroupAlgebras.R004147

open OpenTanuki

/-- Over the complex numbers, multiplication in the group algebra of the symmetric group `S₃`, in
the group basis with any labelling, has border rank at least 8. -/
theorem main (e : Equiv.Perm (Fin 3) ≃ Fin 6) :
    8 ≤ borderRank (Tensor.groupAlgebra (R := ℂ) e) := by
  rw [Tensor.borderRank_groupAlgebra_congr GroupTables.permThreeLabel e,
    Tensor.groupAlgebra_eq_ofTable _ _ GroupTables.permThreeLabel_table]
  have h := le_borderRank_of_int_koszul (ℂ) (Tensor.ofTable GroupTables.permThreeTable)
    GroupTables.permThreeForms GroupTables.permThreeRows GroupTables.permThreeCols GroupTables.permThreeInverse 1
    GroupTables.permThree_certificate (by norm_num)
  change 15 ≤ 2 * _ at h
  omega

end GroupAlgebras.R004147
