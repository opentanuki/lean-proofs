import OpenTanuki.Algebra.NaiveBounds
import Catalogue.FominKirillovAlgebras

/-! Over every field `F`, multiplication in the Fomin-Kirillov algebra `E_3` over `F` has tensor
rank at most `144`: one product for each pair of basis elements of the algebra, which has dimension
`12`. -/

namespace FominKirillovAlgebras.R008025

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in the Fomin-Kirillov algebra `E_3` over `F` has tensor
rank at most `144`. -/
theorem main (F : Type*) [Field F] :
    bilinearRank (fominKirillovMultiplication F) ≤ 12 * 12 := by
  have h := algebraRank_le_finrank_mul_finrank (R := F) (A := FominKirillovAlgebras F)
  rw [finrank_eq_of_basis (Catalogue.FominKirillovAlgebras.basis F)] at h
  exact h

end FominKirillovAlgebras.R008025
