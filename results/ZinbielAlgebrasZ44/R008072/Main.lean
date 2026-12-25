import OpenTanuki.Algebra.NaiveBounds
import Catalogue.ZinbielAlgebrasZ44

/-! Over every field `F`, multiplication in the Zinbiel algebra `Z⁴₄(α)` over `F` has tensor rank at
most `16`: one product for each pair of basis elements of the algebra, which has dimension `4`. -/

namespace ZinbielAlgebrasZ44.R008072

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in the Zinbiel algebra `Z⁴₄(α)` over `F` has tensor rank at
most `16`. -/
theorem main (F : Type*) [Field F] (α : F) :
    bilinearRank (zinbielZ44Multiplication F α) ≤ 4 * 4 := by
  have h := algebraRank_le_finrank_mul_finrank (R := F) (A := ZinbielAlgebrasZ44 F α)
  rw [finrank_eq_of_basis (Catalogue.ZinbielAlgebrasZ44.basis F α)] at h
  exact h

end ZinbielAlgebrasZ44.R008072
