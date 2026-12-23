import OpenTanuki.Catalogue.GroupTables
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, multiplication in the group algebra of the dihedral group of order 12,
in the group basis with any labelling, has border rank at least 16. A Koszul flattening of a
restriction to three linear forms has a 31 × 31 submatrix with an integer inverse up to the factor
2187. -/

namespace GroupAlgebras.R004155

open OpenTanuki

/-- Over the complex numbers, multiplication in the group algebra of the dihedral group of order 12,
in the group basis with any labelling, has border rank at least 16. -/
theorem main (e : DihedralGroup 6 ≃ Fin 12) :
    16 ≤ borderRank (Tensor.groupAlgebra (R := ℂ) e) := by
  rw [Tensor.borderRank_groupAlgebra_congr GroupTables.dihedral6Label e,
    Tensor.groupAlgebra_eq_ofTable _ _ GroupTables.dihedral6Label_table]
  have h := le_borderRank_of_int_koszul (ℂ) (Tensor.ofTable GroupTables.dihedral6Table)
    GroupTables.dihedral6Forms GroupTables.dihedral6Rows GroupTables.dihedral6Cols GroupTables.dihedral6Inverse 2187
    GroupTables.dihedral6_certificate (by norm_num)
  change 31 ≤ 2 * _ at h
  omega

end GroupAlgebras.R004155
