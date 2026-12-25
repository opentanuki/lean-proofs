import OpenTanuki.Algebra.NaiveBounds
import Catalogue.ZinbielAlgebrasZ45

/-! Over every field `F`, multiplication in the Zinbiel algebra `Z⁴₅(α)` over `F` has tensor rank at
most `16`: one product for each pair of basis elements of the algebra, which has dimension `4`. -/

namespace ZinbielAlgebrasZ45.R008074

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in the Zinbiel algebra `Z⁴₅(α)` over `F` has tensor rank at
most `16`. -/
theorem main (F : Type*) [Field F] (α : F) :
    bilinearRank (zinbielZ45Multiplication F α) ≤ 4 * 4 := by
  have h := algebraRank_le_finrank_mul_finrank (R := F) (A := ZinbielAlgebrasZ45 F α)
  rw [finrank_eq_of_basis (Catalogue.ZinbielAlgebrasZ45.basis F α)] at h
  exact h

end ZinbielAlgebrasZ45.R008074
