import OpenTanuki.Catalogue.GroupTables
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, multiplication in the group algebra of the dihedral group of order 10,
in the group basis with any labelling, has border rank at least 14. A Koszul flattening of a
restriction to three linear forms has a 27 × 27 submatrix with an integer inverse up to the factor
160. -/

namespace GroupAlgebras.R004151

open OpenTanuki

/-- Over the complex numbers, multiplication in the group algebra of the dihedral group of order 10,
in the group basis with any labelling, has border rank at least 14. -/
theorem main (e : DihedralGroup 5 ≃ Fin 10) :
    14 ≤ borderRank (Tensor.groupAlgebra (R := ℂ) e) := by
  rw [Tensor.borderRank_groupAlgebra_congr GroupTables.dihedral5Label e,
    Tensor.groupAlgebra_eq_ofTable _ _ GroupTables.dihedral5Label_table]
  have h := le_borderRank_of_int_koszul (ℂ) (Tensor.ofTable GroupTables.dihedral5Table)
    GroupTables.dihedral5Forms GroupTables.dihedral5Rows GroupTables.dihedral5Cols GroupTables.dihedral5Inverse 160
    GroupTables.dihedral5_certificate (by norm_num)
  change 27 ≤ 2 * _ at h
  omega

end GroupAlgebras.R004151
