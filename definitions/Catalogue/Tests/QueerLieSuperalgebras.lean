import Catalogue.QueerLieSuperalgebras
import Catalogue.Tests.Support.LeibnizNilpotent

/-! Checks of the definitions of the queer Lie superalgebras against the records O000220 and
M000470, with values computed outside Lean by solving for the coordinates of the supercommutators of
the block matrices `((A, B), (B, A))` in the record's basis: all structure constants of `𝔮(1)` and
`𝔮(2)`. -/

namespace Catalogue.Tests.QueerLieSuperalgebras

open Catalogue OpenTanuki MvPolynomial Module

/-- The structure constants of `𝔮(1)`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 2, QueerLieSuperalgebras.tensor 1 ℤ a b c =
    tableEntry [(1, 1, 0, 2)] a b c := by
  decide

/-- The structure constants of `𝔮(2)`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 8, QueerLieSuperalgebras.tensor 2 ℤ a b c =
    tableEntry [(0, 1, 1, 1), (0, 2, 2, -1), (0, 5, 5, 1), (0, 6, 6, -1), (1, 0, 1, -1), (1, 2, 0, 1),
      (1, 2, 3, -1), (1, 3, 1, 1), (1, 4, 5, -1), (1, 6, 4, 1), (1, 6, 7, -1), (1, 7, 5, 1),
      (2, 0, 2, 1), (2, 1, 0, -1), (2, 1, 3, 1), (2, 3, 2, -1), (2, 4, 6, 1), (2, 5, 4, -1),
      (2, 5, 7, 1), (2, 7, 6, -1), (3, 1, 1, -1), (3, 2, 2, 1), (3, 5, 5, -1), (3, 6, 6, 1),
      (4, 1, 5, 1), (4, 2, 6, -1), (4, 4, 0, 2), (4, 5, 1, 1), (4, 6, 2, 1), (5, 0, 5, -1),
      (5, 2, 4, 1), (5, 2, 7, -1), (5, 3, 5, 1), (5, 4, 1, 1), (5, 6, 0, 1), (5, 6, 3, 1),
      (5, 7, 1, 1), (6, 0, 6, 1), (6, 1, 4, -1), (6, 1, 7, 1), (6, 3, 6, -1), (6, 4, 2, 1),
      (6, 5, 0, 1), (6, 5, 3, 1), (6, 7, 2, 1), (7, 1, 5, -1), (7, 2, 6, 1), (7, 5, 1, 1),
      (7, 6, 2, 1), (7, 7, 3, 2)] a b c := by
  decide

end Catalogue.Tests.QueerLieSuperalgebras
