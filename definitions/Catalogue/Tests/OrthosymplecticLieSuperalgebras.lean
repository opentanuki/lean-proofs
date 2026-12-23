import Catalogue.OrthosymplecticLieSuperalgebras
import Catalogue.Tests.Support.LeibnizNilpotent
import Mathlib.Algebra.Field.ZMod

/-! Checks of the definitions of the orthosymplectic Lie superalgebras against the records O000219
and M000469, with values computed outside Lean from the record's basis, after checking that every
basis matrix satisfies the defining condition with the form `β`, by solving for the coordinates of
the supercommutators: all structure constants of `𝔬𝔰𝔭(1|2)` and of `𝔬𝔰𝔭(1|4)`, the latter row by
row, over the field with seven elements, where the coordinates `1/2` that the basis elements
`2 E_{i,n+i}` and `2 E_{n+i,i}` produce are `4`. -/

namespace Catalogue.Tests.OrthosymplecticLieSuperalgebras

open Catalogue OpenTanuki MvPolynomial Module

/-- The field with seven elements. -/
instance : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-- The inverse `4` of `2` in the field with seven elements. -/
instance : Invertible (2 : ZMod 7) := ⟨4, by decide, by decide⟩

/-- The structure constants of `𝔬𝔰𝔭(1|2)` over `𝔽_7`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 5, OrthosymplecticLieSuperalgebras.tensor 1 (ZMod 7) a b c =
    tableEntry [(0, 1, 1, 2), (0, 2, 2, 5), (0, 3, 3, 1), (0, 4, 4, 6), (1, 0, 1, 5), (1, 2, 0, 4),
      (1, 4, 3, 2), (2, 0, 2, 2), (2, 1, 0, 3), (2, 3, 4, 2), (3, 0, 3, 6), (3, 2, 4, 5),
      (3, 3, 1, 6), (3, 4, 0, 1), (4, 0, 4, 1), (4, 1, 3, 5), (4, 3, 0, 1), (4, 4, 2, 1)] a b c := by
  decide

/-- The brackets of the basis element at the index 0 of `𝔬𝔰𝔭(1|4)` with all basis elements, over
`𝔽_7`, entries `(b, c, v)`. -/
example : ∀ b c : Fin 14, OrthosymplecticLieSuperalgebras.tensor 2 (ZMod 7) 0 b c =
    tableEntry (([(1, 1, 1), (2, 2, 6), (4, 4, 2), (5, 5, 1), (7, 7, 5), (8, 8, 6), (10, 10, 1), (12, 12, 6)] : List (ℕ × ℕ × ZMod 7)).map fun e => (0, e)) 0 b c := by
  decide

/-- The brackets of the basis element at the index 1 of `𝔬𝔰𝔭(1|4)` with all basis elements, over
`𝔽_7`, entries `(b, c, v)`. -/
example : ∀ b c : Fin 14, OrthosymplecticLieSuperalgebras.tensor 2 (ZMod 7) 1 b c =
    tableEntry (([(0, 1, 6), (2, 0, 1), (2, 3, 6), (3, 1, 1), (5, 4, 1), (6, 5, 2), (7, 8, 5), (8, 9, 6), (11, 10, 1), (12, 13, 6)] : List (ℕ × ℕ × ZMod 7)).map fun e => (1, e)) 1 b c := by
  decide

/-- The brackets of the basis element at the index 2 of `𝔬𝔰𝔭(1|4)` with all basis elements, over
`𝔽_7`, entries `(b, c, v)`. -/
example : ∀ b c : Fin 14, OrthosymplecticLieSuperalgebras.tensor 2 (ZMod 7) 2 b c =
    tableEntry (([(0, 2, 1), (1, 0, 6), (1, 3, 1), (3, 2, 6), (4, 5, 2), (5, 6, 1), (8, 7, 6), (9, 8, 5), (10, 11, 1), (13, 12, 6)] : List (ℕ × ℕ × ZMod 7)).map fun e => (2, e)) 2 b c := by
  decide

/-- The brackets of the basis element at the index 3 of `𝔬𝔰𝔭(1|4)` with all basis elements, over
`𝔽_7`, entries `(b, c, v)`. -/
example : ∀ b c : Fin 14, OrthosymplecticLieSuperalgebras.tensor 2 (ZMod 7) 3 b c =
    tableEntry (([(1, 1, 6), (2, 2, 1), (5, 5, 1), (6, 6, 2), (8, 8, 6), (9, 9, 5), (11, 11, 1), (13, 13, 6)] : List (ℕ × ℕ × ZMod 7)).map fun e => (3, e)) 3 b c := by
  decide

/-- The brackets of the basis element at the index 4 of `𝔬𝔰𝔭(1|4)` with all basis elements, over
`𝔽_7`, entries `(b, c, v)`. -/
example : ∀ b c : Fin 14, OrthosymplecticLieSuperalgebras.tensor 2 (ZMod 7) 4 b c =
    tableEntry (([(0, 4, 5), (2, 5, 5), (7, 0, 4), (8, 1, 2), (12, 10, 2)] : List (ℕ × ℕ × ZMod 7)).map fun e => (4, e)) 4 b c := by
  decide

/-- The brackets of the basis element at the index 5 of `𝔬𝔰𝔭(1|4)` with all basis elements, over
`𝔽_7`, entries `(b, c, v)`. -/
example : ∀ b c : Fin 14, OrthosymplecticLieSuperalgebras.tensor 2 (ZMod 7) 5 b c =
    tableEntry (([(0, 5, 6), (1, 4, 6), (2, 6, 6), (3, 5, 6), (7, 2, 2), (8, 0, 1), (8, 3, 1), (9, 1, 2), (12, 11, 1), (13, 10, 1)] : List (ℕ × ℕ × ZMod 7)).map fun e => (5, e)) 5 b c := by
  decide

/-- The brackets of the basis element at the index 6 of `𝔬𝔰𝔭(1|4)` with all basis elements, over
`𝔽_7`, entries `(b, c, v)`. -/
example : ∀ b c : Fin 14, OrthosymplecticLieSuperalgebras.tensor 2 (ZMod 7) 6 b c =
    tableEntry (([(1, 5, 5), (3, 6, 5), (8, 2, 2), (9, 3, 4), (13, 11, 2)] : List (ℕ × ℕ × ZMod 7)).map fun e => (6, e)) 6 b c := by
  decide

/-- The brackets of the basis element at the index 7 of `𝔬𝔰𝔭(1|4)` with all basis elements, over
`𝔽_7`, entries `(b, c, v)`. -/
example : ∀ b c : Fin 14, OrthosymplecticLieSuperalgebras.tensor 2 (ZMod 7) 7 b c =
    tableEntry (([(0, 7, 2), (1, 8, 2), (4, 0, 3), (5, 2, 5), (10, 12, 2)] : List (ℕ × ℕ × ZMod 7)).map fun e => (7, e)) 7 b c := by
  decide

/-- The brackets of the basis element at the index 8 of `𝔬𝔰𝔭(1|4)` with all basis elements, over
`𝔽_7`, entries `(b, c, v)`. -/
example : ∀ b c : Fin 14, OrthosymplecticLieSuperalgebras.tensor 2 (ZMod 7) 8 b c =
    tableEntry (([(0, 8, 1), (1, 9, 1), (2, 7, 1), (3, 8, 1), (4, 1, 5), (5, 0, 6), (5, 3, 6), (6, 2, 5), (10, 13, 1), (11, 12, 1)] : List (ℕ × ℕ × ZMod 7)).map fun e => (8, e)) 8 b c := by
  decide

/-- The brackets of the basis element at the index 9 of `𝔬𝔰𝔭(1|4)` with all basis elements, over
`𝔽_7`, entries `(b, c, v)`. -/
example : ∀ b c : Fin 14, OrthosymplecticLieSuperalgebras.tensor 2 (ZMod 7) 9 b c =
    tableEntry (([(2, 8, 2), (3, 9, 2), (5, 1, 5), (6, 3, 3), (11, 13, 2)] : List (ℕ × ℕ × ZMod 7)).map fun e => (9, e)) 9 b c := by
  decide

/-- The brackets of the basis element at the index 10 of `𝔬𝔰𝔭(1|4)` with all basis elements, over
`𝔽_7`, entries `(b, c, v)`. -/
example : ∀ b c : Fin 14, OrthosymplecticLieSuperalgebras.tensor 2 (ZMod 7) 10 b c =
    tableEntry (([(0, 10, 6), (2, 11, 6), (7, 12, 5), (8, 13, 6), (10, 4, 6), (11, 5, 6), (12, 0, 1), (13, 1, 1)] : List (ℕ × ℕ × ZMod 7)).map fun e => (10, e)) 10 b c := by
  decide

/-- The brackets of the basis element at the index 11 of `𝔬𝔰𝔭(1|4)` with all basis elements, over
`𝔽_7`, entries `(b, c, v)`. -/
example : ∀ b c : Fin 14, OrthosymplecticLieSuperalgebras.tensor 2 (ZMod 7) 11 b c =
    tableEntry (([(1, 10, 6), (3, 11, 6), (8, 12, 6), (9, 13, 5), (10, 5, 6), (11, 6, 6), (12, 2, 1), (13, 3, 1)] : List (ℕ × ℕ × ZMod 7)).map fun e => (11, e)) 11 b c := by
  decide

/-- The brackets of the basis element at the index 12 of `𝔬𝔰𝔭(1|4)` with all basis elements, over
`𝔽_7`, entries `(b, c, v)`. -/
example : ∀ b c : Fin 14, OrthosymplecticLieSuperalgebras.tensor 2 (ZMod 7) 12 b c =
    tableEntry (([(0, 12, 1), (1, 13, 1), (4, 10, 5), (5, 11, 6), (10, 0, 1), (11, 2, 1), (12, 7, 1), (13, 8, 1)] : List (ℕ × ℕ × ZMod 7)).map fun e => (12, e)) 12 b c := by
  decide

/-- The brackets of the basis element at the index 13 of `𝔬𝔰𝔭(1|4)` with all basis elements, over
`𝔽_7`, entries `(b, c, v)`. -/
example : ∀ b c : Fin 14, OrthosymplecticLieSuperalgebras.tensor 2 (ZMod 7) 13 b c =
    tableEntry (([(2, 12, 1), (3, 13, 1), (5, 10, 6), (6, 11, 5), (10, 1, 1), (11, 3, 1), (12, 8, 1), (13, 9, 1)] : List (ℕ × ℕ × ZMod 7)).map fun e => (13, e)) 13 b c := by
  decide

end Catalogue.Tests.OrthosymplecticLieSuperalgebras
