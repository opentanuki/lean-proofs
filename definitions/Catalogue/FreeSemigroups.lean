import Mathlib.Algebra.Free

/-! The free semigroups: O000635 (Free semigroups).

The free semigroup `X_k^+` on the alphabet `X_k = {x_1, …, x_k}` is Mathlib's
`FreeSemigroup (Fin k)`. Its elements are the nonempty finite words, stored as a first letter and
a list of further letters; the letter `x_{i+1}` is `FreeSemigroup.of i` for `i : Fin k`, and the
product is concatenation. -/

namespace Catalogue

/-- The free semigroup `X_k^+` on `k` letters: the nonempty finite words in the letters
`x_1, …, x_k`, numbered `0, …, k - 1`, with concatenation as product. -/
abbrev FreeSemigroups (k : ℕ) : Type := FreeSemigroup (Fin k)

end Catalogue
