import OpenTanuki.Catalogue.GroupTables
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, multiplication in the group algebra of the dihedral group of order 14,
in the group basis with any labelling, has border rank at least 20. A Koszul flattening of a
restriction to three linear forms has a 39 × 39 submatrix with an integer inverse up to the factor
870. -/

namespace GroupAlgebras.R004159

open OpenTanuki

/-- Over the complex numbers, multiplication in the group algebra of the dihedral group of order 14,
in the group basis with any labelling, has border rank at least 20. -/
theorem main (e : DihedralGroup 7 ≃ Fin 14) :
    20 ≤ borderRank (Tensor.groupAlgebra (R := ℂ) e) := by
  rw [Tensor.borderRank_groupAlgebra_congr GroupTables.dihedral7Label e,
    Tensor.groupAlgebra_eq_ofTable _ _ GroupTables.dihedral7Label_table]
  have h := le_borderRank_of_int_koszul (ℂ) (Tensor.ofTable GroupTables.dihedral7Table)
    GroupTables.dihedral7Forms GroupTables.dihedral7Rows GroupTables.dihedral7Cols GroupTables.dihedral7Inverse 870
    GroupTables.dihedral7_certificate (by norm_num)
  change 39 ≤ 2 * _ at h
  omega

end GroupAlgebras.R004159
