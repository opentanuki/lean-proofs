import Mathlib.Algebra.Free

/-! The free magmas: O000630 (Free magmas).

The free magma `M_k` on the letters `x_1, …, x_k` is Mathlib's `FreeMagma (Fin k)`. Its elements
are the nonassociative words: the letter `x_{i+1}` is `FreeMagma.of i` for `i : Fin k`, and the
product of two words `u` and `v` is the word `u * v := (uv)`. -/

namespace Catalogue

/-- The free magma `M_k` on `k` letters: the nonassociative words in the letters `x_1, …, x_k`,
numbered `0, …, k - 1`, with the product `u · v := (uv)`. -/
abbrev FreeMagmas (k : ℕ) : Type := FreeMagma (Fin k)

end Catalogue
