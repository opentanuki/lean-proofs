import OpenTanuki.Algebra.NaiveBounds
import Catalogue.OctonionsCharacteristic2

/-! Over every field of characteristic `2`, the octonion commutator `(x, y) ↦ x y - y x` has tensor
rank at most `8^2 = 64`: expanding both factors in the basis writes it with one product for each
pair of basis elements. -/

namespace OctonionsCharacteristic2.R007098

open OpenTanuki Catalogue Module

/-- Over every field `F` of characteristic `2`, the octonion commutator has tensor rank at most `8 ^
2`, one product for each pair of basis elements. -/
theorem main (F : Type*) [Field F] [CharP F 2] :
    bilinearRank (octonionCommutatorCharacteristic2 F) ≤ 8 ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (octonionCommutatorCharacteristic2 F)
  rw [finrank_eq_of_basis (OctonionsCharacteristic2.basis F)] at h
  exact le_of_le_of_eq h (sq _).symm

end OctonionsCharacteristic2.R007098
