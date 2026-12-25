import OpenTanuki.Algebra.NaiveBounds
import Catalogue.SpecialLinearLieAlgebras

/-! Over every field, the Killing form of the special linear Lie algebra `sl_n(F)` has tensor rank
at most the dimension `n * n - 1` of the Lie algebra. A bilinear form with values in a space of
dimension one is a sum of one product for each basis element of the first factor, namely the
coordinate in that element times the value of the form on that element. -/

namespace SpecialLinearLieAlgebras.R007059

open OpenTanuki Catalogue Module

/-- Over every field, the Killing form of the special linear Lie algebra `sl_n(F)` has tensor rank
at most `n * n - 1`, the dimension of the Lie algebra: its output is a single scalar, so one product
for each basis element of the first factor suffices. -/
theorem main (n : ℕ) (F : Type*) [Field F] :
    bilinearRank (specialLinearLieKillingForm n F) ≤ n * n - 1 := by
  have h := bilinearRank_le_finrank_mul_finrank_output (specialLinearLieKillingForm n F)
  rw [finrank_eq_of_basis (SpecialLinearLieAlgebras.basis n F), Module.finrank_fin_fun, Nat.mul_one] at h
  exact h

end SpecialLinearLieAlgebras.R007059
