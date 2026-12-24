import Catalogue.TruncatedFreeMagmaAlgebras

/-! Checks of the definition of the truncated free magma algebras against the record O000632, with
values computed outside Lean by enumerating the words of degree at most `d` in the record's order:
the dimensions `22` for `k = 2, d = 3`, `4` for `k = 1, d = 3`, `12` for `k = 3, d = 2`, and `23`
for `k = 1, d = 5` (the sums `∑_{m=1}^{d} C_{m-1} k^m`), the positions of four words, and two
structure constants. -/

namespace Catalogue.Tests.TruncatedFreeMagmaAlgebras

open Catalogue TruncatedFreeMagmaAlgebras FreeMagma

/-- The dimensions `22`, `4`, `12`, and `23`. -/
example : dim 2 3 = 22 ∧ dim 1 3 = 4 ∧ dim 3 2 = 12 ∧ dim 1 5 = 23 := by
  decide

/-- For `k = 2` and `d = 3`, the words at the positions `3`, `6`, `15`, and `20` are `(x_1x_2)`,
`(x_1(x_1x_1))`, `((x_1x_1)x_2)`, and `((x_2x_2)x_1)`. -/
example : word 2 3 ⟨3, by decide⟩ = of 0 * of 1 ∧ word 2 3 ⟨6, by decide⟩ = of 0 * (of 0 * of 0) ∧
    word 2 3 ⟨15, by decide⟩ = (of 0 * of 0) * of 1 ∧
    word 2 3 ⟨20, by decide⟩ = (of 1 * of 1) * of 0 := by
  decide

/-- For `k = 2` and `d = 3`, the product of `(x_1x_1)` (position `2`) and `x_2` (position `1`)
has the coefficient `1` at `((x_1x_1)x_2)` (position `15`), and the square of `(x_1x_1)`, of
degree four, vanishes at that position. -/
example : tensor 2 3 ℤ ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨15, by decide⟩ = 1 ∧
    tensor 2 3 ℤ ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨15, by decide⟩ = 0 := by
  decide

end Catalogue.Tests.TruncatedFreeMagmaAlgebras
