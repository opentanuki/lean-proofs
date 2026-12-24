import Mathlib.Algebra.FreeMonoid.Basic

/-! The free monoids: O000633 (Free monoids).

The free monoid `X_k^*` on the alphabet `X_k = {x_1, …, x_k}` is Mathlib's `FreeMonoid (Fin k)`.
Its elements are the finite words, the letter `x_{i+1}` is `FreeMonoid.of i` for `i : Fin k`, the
product is concatenation, and the empty word is the identity. -/

namespace Catalogue

/-- The free monoid `X_k^*` on `k` letters: the finite words in the letters `x_1, …, x_k`,
numbered `0, …, k - 1`, including the empty word, with concatenation as product. -/
abbrev FreeMonoids (k : ℕ) : Type := FreeMonoid (Fin k)

end Catalogue
