import OpenTanuki.Algebra.NaiveBounds
import Catalogue.SymmetricNakayamaAlgebras

/-! Over every field `F`, multiplication in the symmetric Nakayama algebra `N(r, m)` over `F` has
tensor rank at most `r² (m r + 1)²`: one product for each pair of basis elements of the algebra,
which has dimension `r (m r + 1)`. -/

namespace SymmetricNakayamaAlgebras.R008056

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in the symmetric Nakayama algebra `N(r, m)` over `F` has
tensor rank at most `r² (m r + 1)²`. -/
theorem main (r m : ℕ) (F : Type*) [Field F] :
    bilinearRank (symmetricNakayamaMultiplication r m F) ≤
      (r * (m * r + 1)) * (r * (m * r + 1)) := by
  have h := algebraRank_le_finrank_mul_finrank (R := F) (A := SymmetricNakayamaAlgebras r m F)
  rw [finrank_eq_of_basis (Catalogue.SymmetricNakayamaAlgebras.basis r m F)] at h
  exact h

end SymmetricNakayamaAlgebras.R008056
