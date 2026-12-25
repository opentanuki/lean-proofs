import OpenTanuki.Algebra.NaiveBounds
import Catalogue.FominKirillovAlgebras

/-! Over every field `F`, the commutator `x y - y x` of the Fomin-Kirillov algebra `E_3` over `F`
has tensor rank at most `144`: one product for each pair of basis elements of the algebra, which has
dimension `12`. -/

namespace FominKirillovAlgebras.R008026

open OpenTanuki Catalogue Module

/-- Over every field `F`, the commutator `x y - y x` of the Fomin-Kirillov algebra `E_3` over `F`
has tensor rank at most `144`. -/
theorem main (F : Type*) [Field F] :
    bilinearRank (fominKirillovCommutator F) ≤ 12 * 12 := by
  have h := bilinearRank_le_finrank_mul_finrank (fominKirillovCommutator F)
  rw [finrank_eq_of_basis (Catalogue.FominKirillovAlgebras.basis F)] at h
  exact h

end FominKirillovAlgebras.R008026
