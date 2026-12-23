import Catalogue.FreeNilpotentLieAlgebras
import Catalogue.Tests.Support.LeibnizNilpotent

/-! Checks of the definitions of the free nilpotent Lie algebras against the records O000207 and
M000457, with values computed outside Lean by embedding the Hall elements in the free associative
algebra and solving for the coordinates of their brackets: the Hall basis of `𝔣_{2,3}` from the
record, the dimensions against Witt's formula, all structure constants of `𝔣_{2,3}`, `𝔣_{2,4}`,
`𝔣_{3,2}`, and `𝔣_{3,3}`, which for `𝔣_{2,4}` are also those of the result module R004240, and the
Jacobi identity on basis elements of `𝔣_{2,3}` and `𝔣_{2,4}`. -/

namespace Catalogue.Tests.FreeNilpotentLieAlgebras

open Catalogue OpenTanuki MvPolynomial Module FreeNilpotentLieAlgebras

/-- The Hall basis of `𝔣_{2,3}`: `x, y, [x, y], [x, [x, y]], [y, [x, y]]`, as in the record. -/
example : FreeNilpotentLieAlgebras.hallList 2 3 =
    [.leaf 0, .leaf 1, .node (.leaf 0) (.leaf 1), .node (.leaf 0) (.node (.leaf 0) (.leaf 1)), .node (.leaf 1) (.node (.leaf 0) (.leaf 1))] := by
  decide

/-- The dimensions agree with Witt's formula `∑_{k ≤ c} (1/k) ∑_{j ∣ k} μ(j) r^{k/j}`. -/
example : (FreeNilpotentLieAlgebras.hallList 2 3).length = 5 ∧
    (FreeNilpotentLieAlgebras.hallList 2 4).length = 8 ∧
    (FreeNilpotentLieAlgebras.hallList 2 5).length = 14 ∧
    (FreeNilpotentLieAlgebras.hallList 3 2).length = 6 ∧
    (FreeNilpotentLieAlgebras.hallList 3 3).length = 14 ∧
    (FreeNilpotentLieAlgebras.hallList 4 2).length = 10 := by
  decide

/-- The structure constants of `𝔣_{2,3}` in the Hall basis, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin (FreeNilpotentLieAlgebras.hallList 2 3).length, FreeNilpotentLieAlgebras.tensor 2 3 ℤ a b c =
    tableEntry [(0, 1, 2, 1), (0, 2, 3, 1), (1, 0, 2, -1), (1, 2, 4, 1), (2, 0, 3, -1), (2, 1, 4, -1)] a b c := by
  decide

/-- The structure constants of `𝔣_{2,4}` in the Hall basis, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin (FreeNilpotentLieAlgebras.hallList 2 4).length, FreeNilpotentLieAlgebras.tensor 2 4 ℤ a b c =
    tableEntry [(0, 1, 2, 1), (0, 2, 3, 1), (0, 3, 5, 1), (0, 4, 6, 1), (1, 0, 2, -1), (1, 2, 4, 1),
      (1, 3, 6, 1), (1, 4, 7, 1), (2, 0, 3, -1), (2, 1, 4, -1), (3, 0, 5, -1), (3, 1, 6, -1),
      (4, 0, 6, -1), (4, 1, 7, -1)] a b c := by
  decide

/-- The structure constants of `𝔣_{3,2}` in the Hall basis, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin (FreeNilpotentLieAlgebras.hallList 3 2).length, FreeNilpotentLieAlgebras.tensor 3 2 ℤ a b c =
    tableEntry [(0, 1, 3, 1), (0, 2, 4, 1), (1, 0, 3, -1), (1, 2, 5, 1), (2, 0, 4, -1), (2, 1, 5, -1)] a b c := by
  decide

/-- The structure constants of `𝔣_{3,3}` in the Hall basis, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin (FreeNilpotentLieAlgebras.hallList 3 3).length, FreeNilpotentLieAlgebras.tensor 3 3 ℤ a b c =
    tableEntry [(0, 1, 3, 1), (0, 2, 4, 1), (0, 3, 6, 1), (0, 4, 7, 1), (0, 5, 9, 1), (0, 5, 11, -1),
      (1, 0, 3, -1), (1, 2, 5, 1), (1, 3, 8, 1), (1, 4, 9, 1), (1, 5, 10, 1), (2, 0, 4, -1),
      (2, 1, 5, -1), (2, 3, 11, 1), (2, 4, 12, 1), (2, 5, 13, 1), (3, 0, 6, -1),
      (3, 1, 8, -1), (3, 2, 11, -1), (4, 0, 7, -1), (4, 1, 9, -1), (4, 2, 12, -1),
      (5, 0, 9, -1), (5, 0, 11, 1), (5, 1, 10, -1), (5, 2, 13, -1)] a b c := by
  decide

/-- The Jacobi identity on basis elements of `𝔣_{2,3}`. -/
example : ∀ i j k l : Fin (FreeNilpotentLieAlgebras.hallList 2 3).length, ∑ m, FreeNilpotentLieAlgebras.tensor 2 3 ℤ j k m * FreeNilpotentLieAlgebras.tensor 2 3 ℤ i m l =
    ∑ m, FreeNilpotentLieAlgebras.tensor 2 3 ℤ i j m * FreeNilpotentLieAlgebras.tensor 2 3 ℤ m k l + ∑ m, FreeNilpotentLieAlgebras.tensor 2 3 ℤ i k m * FreeNilpotentLieAlgebras.tensor 2 3 ℤ j m l := by
  decide

/-- The Jacobi identity on basis elements of `𝔣_{2,4}`. -/
example : ∀ i j k l : Fin (FreeNilpotentLieAlgebras.hallList 2 4).length, ∑ m, FreeNilpotentLieAlgebras.tensor 2 4 ℤ j k m * FreeNilpotentLieAlgebras.tensor 2 4 ℤ i m l =
    ∑ m, FreeNilpotentLieAlgebras.tensor 2 4 ℤ i j m * FreeNilpotentLieAlgebras.tensor 2 4 ℤ m k l + ∑ m, FreeNilpotentLieAlgebras.tensor 2 4 ℤ i k m * FreeNilpotentLieAlgebras.tensor 2 4 ℤ j m l := by
  decide

end Catalogue.Tests.FreeNilpotentLieAlgebras
