import Catalogue.KaplanskyTypeFourLieAlgebras
import Catalogue.Tests.Support.LeibnizNilpotent
import Mathlib.Algebra.Field.ZMod

/-! Checks of the definitions of the Kaplansky type-four Lie algebras against the records O000214
and M000464, with values computed outside Lean from the record's brackets
`[e_u, e_v] = B(u, v) e_{u+v}` for the chosen form `Q` and the basis in lexicographic order of `u`:
the dimensions for `m = 1, 2, 3`, all structure constants for `m = 2`, the Jacobi identity on basis
elements for `m = 2` and `a = 0`, and a bracket at a sample point. -/

namespace Catalogue.Tests.KaplanskyTypeFourLieAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-- The dimension `|Γ| = 2^{2m-1} - (-1)^a 2^{m-1}` for `m = 1, 2, 3` and `a = 0, 1`. -/
example : (KaplanskyTypeFourLieAlgebras.gamma 1 0).length = 1 ∧
    (KaplanskyTypeFourLieAlgebras.gamma 1 1).length = 3 ∧
    (KaplanskyTypeFourLieAlgebras.gamma 2 0).length = 6 ∧
    (KaplanskyTypeFourLieAlgebras.gamma 2 1).length = 10 ∧
    (KaplanskyTypeFourLieAlgebras.gamma 3 0).length = 28 ∧
    (KaplanskyTypeFourLieAlgebras.gamma 3 1).length = 36 := by
  decide

/-- The structure constants of `Kap_{4,0}(4)` over `𝔽_2`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin (KaplanskyTypeFourLieAlgebras.gamma 2 0).length, KaplanskyTypeFourLieAlgebras.tensor 2 0 (ZMod 2) a b c =
    tableEntry [(0, 3, 5, 1), (0, 5, 3, 1), (1, 2, 4, 1), (1, 4, 2, 1), (2, 1, 4, 1), (2, 4, 1, 1),
      (3, 0, 5, 1), (3, 5, 0, 1), (4, 1, 2, 1), (4, 2, 1, 1), (5, 0, 3, 1), (5, 3, 0, 1)] a b c := by
  decide

/-- The structure constants of `Kap_{4,1}(4)` over `𝔽_2`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin (KaplanskyTypeFourLieAlgebras.gamma 2 1).length, KaplanskyTypeFourLieAlgebras.tensor 2 1 (ZMod 2) a b c =
    tableEntry [(0, 4, 6, 1), (0, 5, 7, 1), (0, 6, 4, 1), (0, 7, 5, 1), (0, 8, 9, 1), (0, 9, 8, 1),
      (1, 2, 3, 1), (1, 3, 2, 1), (1, 4, 7, 1), (1, 5, 6, 1), (1, 6, 5, 1), (1, 7, 4, 1),
      (2, 1, 3, 1), (2, 3, 1, 1), (2, 5, 8, 1), (2, 7, 9, 1), (2, 8, 5, 1), (2, 9, 7, 1),
      (3, 1, 2, 1), (3, 2, 1, 1), (3, 4, 9, 1), (3, 6, 8, 1), (3, 8, 6, 1), (3, 9, 4, 1),
      (4, 0, 6, 1), (4, 1, 7, 1), (4, 3, 9, 1), (4, 6, 0, 1), (4, 7, 1, 1), (4, 9, 3, 1),
      (5, 0, 7, 1), (5, 1, 6, 1), (5, 2, 8, 1), (5, 6, 1, 1), (5, 7, 0, 1), (5, 8, 2, 1),
      (6, 0, 4, 1), (6, 1, 5, 1), (6, 3, 8, 1), (6, 4, 0, 1), (6, 5, 1, 1), (6, 8, 3, 1),
      (7, 0, 5, 1), (7, 1, 4, 1), (7, 2, 9, 1), (7, 4, 1, 1), (7, 5, 0, 1), (7, 9, 2, 1),
      (8, 0, 9, 1), (8, 2, 5, 1), (8, 3, 6, 1), (8, 5, 2, 1), (8, 6, 3, 1), (8, 9, 0, 1),
      (9, 0, 8, 1), (9, 2, 7, 1), (9, 3, 4, 1), (9, 4, 3, 1), (9, 7, 2, 1), (9, 8, 0, 1)] a b c := by
  decide

/-- The Jacobi identity on basis elements of `Kap_{4,0}(4)` over `𝔽_2`. -/
example : ∀ i j k l : Fin (KaplanskyTypeFourLieAlgebras.gamma 2 0).length, ∑ m, KaplanskyTypeFourLieAlgebras.tensor 2 0 (ZMod 2) j k m * KaplanskyTypeFourLieAlgebras.tensor 2 0 (ZMod 2) i m l =
    ∑ m, KaplanskyTypeFourLieAlgebras.tensor 2 0 (ZMod 2) i j m * KaplanskyTypeFourLieAlgebras.tensor 2 0 (ZMod 2) m k l + ∑ m, KaplanskyTypeFourLieAlgebras.tensor 2 0 (ZMod 2) i k m * KaplanskyTypeFourLieAlgebras.tensor 2 0 (ZMod 2) j m l := by
  decide

/-- A bracket in `Kap_{4,1}(4)` over `𝔽_2`. -/
example : ∀ k : Fin (KaplanskyTypeFourLieAlgebras.gamma 2 1).length,
    StructAlg.equivFun (kaplanskyTypeFourLieBracket 2 1 (ZMod 2)
      (StructAlg.equivFun.symm fun i => [1, 0, 1, 1, 0, 1, 1, 0, 0, 1].getD i 0)
      (StructAlg.equivFun.symm fun i => [0, 1, 1, 0, 1, 1, 0, 1, 1, 1].getD i 0)) k = [1, 0, 1, 1, 1, 1, 1, 1, 1, 1].getD k 0 := by
  decide

end Catalogue.Tests.KaplanskyTypeFourLieAlgebras
