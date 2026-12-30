import PolynomialMultiplication.R010148.Main
import PolynomialMultiplication.R021917.Main

/-! Over every field with at least `m + n - 2` elements, the product of a polynomial with `m`
coefficients and one with `n` coefficients has tensor rank exactly `m + n - 1`. Evaluation at
`m + n - 2` distinct points and at infinity gives the upper bound, and the lower bound holds over
every field, since the monomials of the product span the output. -/

namespace PolynomialMultiplication.R021918

open OpenTanuki Catalogue

/-- Let `m` and `n` be positive, and let `F` be a field with at least `m + n - 2` elements, that
is, whose cardinality `#F` satisfies `m + n - 2 ≤ #F`. Then polynomial multiplication of a
polynomial with `m` coefficients by one with `n` coefficients has tensor rank `m + n - 1`. -/
theorem main (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (F : Type*) [Field F]
    (hF : ((m + n - 2 : ℕ) : Cardinal) ≤ Cardinal.mk F) :
    bilinearRank (polynomialMultiplication m n F) = m + n - 1 :=
  le_antisymm (R021917.main m n hm hn F hF) (R010148.main m n hm hn F)

end PolynomialMultiplication.R021918
