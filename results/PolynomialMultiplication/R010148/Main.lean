import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.PolynomialMultiplication

/-! Over every field, the product of a polynomial with `m` coefficients and one with `n`
coefficients has tensor rank at least `m + n - 1`: every monomial `x^k` of the product is the
product of two monomials of the factors, so the values span the output. -/

namespace PolynomialMultiplication.R010148

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, for positive `m` and `n`, polynomial multiplication of a polynomial with
`m` coefficients by one with `n` coefficients has tensor rank at least `m + n - 1`. -/
theorem main (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (F : Type*) [Field F] :
    m + n - 1 ≤ bilinearRank (polynomialMultiplication m n F) := by
  refine le_bilinearRank_tensorBilin_third _ (fun o =>
    (⟨min (o : ℕ) (m - 1), by omega⟩, ⟨o - min (o : ℕ) (m - 1), by have := o.isLt; omega⟩)) (fun _ => 0)
    (fun o => ?_) (fun o o' hne hz => ?_)
  · simp only [Tensor.polyMul]
    rw [ite_eq_left (by omega)]
    exact one_ne_zero
  · exfalso
    simp only [Tensor.polyMul, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hz
    exact hne (Fin.ext (by omega))

end PolynomialMultiplication.R010148
