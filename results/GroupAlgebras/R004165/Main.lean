import OpenTanuki.Catalogue.GroupTables
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, multiplication in the group algebra of the alternating group `A₄`, in
the group basis with any labelling, has border rank at least 17. A Koszul flattening of a
restriction to three linear forms has a 33 × 33 submatrix with an integer inverse up to the factor
832. -/

namespace GroupAlgebras.R004165

open OpenTanuki

/-- Over the complex numbers, multiplication in the group algebra of the alternating group `A₄`, in
the group basis with any labelling, has border rank at least 17. -/
theorem main (e : alternatingGroup (Fin 4) ≃ Fin 12) :
    17 ≤ borderRank (Tensor.groupAlgebra (R := ℂ) e) := by
  rw [Tensor.borderRank_groupAlgebra_congr GroupTables.alternatingFourLabel e,
    Tensor.groupAlgebra_eq_ofTable _ _ GroupTables.alternatingFourLabel_table]
  have h := le_borderRank_of_int_koszul (ℂ) (Tensor.ofTable GroupTables.alternatingFourTable)
    GroupTables.alternatingFourForms GroupTables.alternatingFourRows GroupTables.alternatingFourCols GroupTables.alternatingFourInverse 832
    GroupTables.alternatingFour_certificate (by norm_num)
  change 33 ≤ 2 * _ at h
  omega

end GroupAlgebras.R004165
