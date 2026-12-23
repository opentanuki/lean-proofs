import OpenTanuki.Catalogue.GroupTables
import Mathlib.Algebra.Field.ZMod

/-! Over the field with two elements, multiplication in the group algebra of the alternating group
`A₄`, in the group basis with any labelling, has border rank at least 15. A Koszul flattening of a
restriction to three linear forms has a 29 × 29 submatrix with an integer inverse up to the factor
555. -/

namespace GroupAlgebras.R003510

open OpenTanuki

/-- Over the field with two elements, multiplication in the group algebra of the alternating group
`A₄`, in the group basis with any labelling, has border rank at least 15. -/
theorem main (e : alternatingGroup (Fin 4) ≃ Fin 12) :
    15 ≤ borderRank (Tensor.groupAlgebra (R := ZMod 2) e) := by
  rw [Tensor.borderRank_groupAlgebra_congr GroupTables.alternatingFourLabel e,
    Tensor.groupAlgebra_eq_ofTable _ _ GroupTables.alternatingFourLabel_table]
  have h := le_borderRank_of_int_koszul (ZMod 2) (Tensor.ofTable GroupTables.alternatingFourTable)
    GroupTables.alternatingFourTwoForms GroupTables.alternatingFourTwoRows GroupTables.alternatingFourTwoCols GroupTables.alternatingFourTwoInverse 555
    GroupTables.alternatingFourTwo_certificate (by decide)
  change 29 ≤ 2 * _ at h
  omega

end GroupAlgebras.R003510
