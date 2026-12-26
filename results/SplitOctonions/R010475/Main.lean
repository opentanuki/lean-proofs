import SplitOctonions.R010474.Main
import OpenTanuki.Border.Transform

/-! Over every field of characteristic `2`, the structure tensors of the split octonions and of the
octonions in characteristic `2` in the basis `e_1, u_1, u_2, u_3, v_1, v_2, v_3, e_2` are equal, so
they have the same border rank, and the border rank `16` of the latter is that of the former. -/

namespace SplitOctonions.R010475

open OpenTanuki Catalogue

/-- Let `F` be a field of characteristic `2`. Then the structure tensors of the split octonions and
of the octonions in characteristic `2` have the same border rank. -/
theorem main (F : Type*) [Field F] [CharP F 2] :
    borderRank (SplitOctonions.tensor F) = borderRank (OctonionsCharacteristic2.tensor F) := by
  rw [OctonionsCharacteristic2.tensor_eq_splitOctonions]

end SplitOctonions.R010475
