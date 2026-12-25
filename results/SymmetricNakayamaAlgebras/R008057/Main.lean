import OpenTanuki.Algebra.NaiveBounds
import Catalogue.SymmetricNakayamaAlgebras

/-! Over every field `F`, the commutator `x y - y x` of the symmetric Nakayama algebra `N(r, m)`
over `F` has tensor rank at most `r² (m r + 1)²`: one product for each pair of basis elements of the
algebra, which has dimension `r (m r + 1)`. -/

namespace SymmetricNakayamaAlgebras.R008057

open OpenTanuki Catalogue Module

/-- Over every field `F`, the commutator `x y - y x` of the symmetric Nakayama algebra `N(r, m)`
over `F` has tensor rank at most `r² (m r + 1)²`. -/
theorem main (r m : ℕ) (F : Type*) [Field F] :
    bilinearRank (symmetricNakayamaCommutator r m F) ≤ (r * (m * r + 1)) * (r * (m * r + 1)) := by
  have h := bilinearRank_le_finrank_mul_finrank (symmetricNakayamaCommutator r m F)
  rw [finrank_eq_of_basis (Catalogue.SymmetricNakayamaAlgebras.basis r m F)] at h
  exact h

end SymmetricNakayamaAlgebras.R008057
