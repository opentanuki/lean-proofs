import Catalogue.SymplecticBlockLieAlgebras
import Catalogue.Tests.Support.LeibnizNilpotent
import Mathlib.Algebra.Field.ZMod

/-! Checks of the definitions of the symplectic Block Lie algebras against the records O000217 and
M000467, with values computed outside Lean from the record's brackets `[e_α, e_β] = ω(α, β) e_{α+β}`
with `e_0 = 0`, for the standard form `ω` and the basis in lexicographic order of `α`: all structure
constants for `m = 1` and `p = 2, 3`, the Jacobi identity on basis elements for `m = 1` and `p = 2`,
a bracket at a sample point for `p = 3`, and for `m = 2` and `p = 2`, where `α_1, α_2` pair with
`α_3, α_4`, the brackets of three basis elements with all others and a bracket at a sample point. -/

namespace Catalogue.Tests.SymplecticBlockLieAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-- The field with three elements. -/
instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The structure constants of `L(𝔽_2^2, ω)` over `𝔽_2`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 3, SymplecticBlockLieAlgebras.tensor 1 2 (ZMod 2) a b c =
    tableEntry [(0, 1, 2, 1), (0, 2, 1, 1), (1, 0, 2, 1), (1, 2, 0, 1), (2, 0, 1, 1), (2, 1, 0, 1)] a b c := by
  decide

/-- The structure constants of `L(𝔽_3^2, ω)` over `𝔽_3`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 8, SymplecticBlockLieAlgebras.tensor 1 3 (ZMod 3) a b c =
    tableEntry [(0, 2, 3, 2), (0, 3, 4, 2), (0, 4, 2, 2), (0, 5, 6, 1), (0, 6, 7, 1), (0, 7, 5, 1),
      (1, 2, 4, 1), (1, 3, 2, 1), (1, 4, 3, 1), (1, 5, 7, 2), (1, 6, 5, 2), (1, 7, 6, 2),
      (2, 0, 3, 1), (2, 1, 4, 2), (2, 3, 6, 1), (2, 4, 7, 2), (2, 6, 0, 1), (2, 7, 1, 2),
      (3, 0, 4, 1), (3, 1, 2, 2), (3, 2, 6, 2), (3, 4, 5, 1), (3, 5, 0, 1), (3, 6, 1, 2),
      (4, 0, 2, 1), (4, 1, 3, 2), (4, 2, 7, 1), (4, 3, 5, 2), (4, 5, 1, 2), (4, 7, 0, 1),
      (5, 0, 6, 2), (5, 1, 7, 1), (5, 3, 0, 2), (5, 4, 1, 1), (5, 6, 3, 2), (5, 7, 4, 1),
      (6, 0, 7, 2), (6, 1, 5, 1), (6, 2, 0, 2), (6, 3, 1, 1), (6, 5, 3, 1), (6, 7, 2, 2),
      (7, 0, 5, 2), (7, 1, 6, 1), (7, 2, 1, 1), (7, 4, 0, 2), (7, 5, 4, 2), (7, 6, 2, 1)] a b c := by
  decide

/-- The Jacobi identity on basis elements of `L(𝔽_2^2, ω)` over `𝔽_2`. -/
example : ∀ i j k l : Fin 3, ∑ m, SymplecticBlockLieAlgebras.tensor 1 2 (ZMod 2) j k m * SymplecticBlockLieAlgebras.tensor 1 2 (ZMod 2) i m l =
    ∑ m, SymplecticBlockLieAlgebras.tensor 1 2 (ZMod 2) i j m * SymplecticBlockLieAlgebras.tensor 1 2 (ZMod 2) m k l + ∑ m, SymplecticBlockLieAlgebras.tensor 1 2 (ZMod 2) i k m * SymplecticBlockLieAlgebras.tensor 1 2 (ZMod 2) j m l := by
  decide

/-- A bracket in `L(𝔽_3^2, ω)` over `𝔽_3`. -/
example : StructAlg.equivFun (symplecticBlockLieBracket 1 3 (ZMod 3)
    (StructAlg.equivFun.symm ![1, 2, 0, 1, 1, 2, 2, 1]) (StructAlg.equivFun.symm ![2, 1, 1, 0, 2, 2, 1, 1])) =
      ![2, 2, 1, 1, 1, 1, 2, 2] := by
  decide

/-- The brackets of `e_α` for `α = (1, 0, 0, 0)`, at the index 7, with all basis elements of
`L(𝔽_2^4, ω)` over `𝔽_2`, entries `(b, c, v)`. -/
example : ∀ b c : Fin (2 ^ (2 * 2) - 1),
    SymplecticBlockLieAlgebras.tensor 2 2 (ZMod 2) ⟨7, by decide⟩ b c =
    tableEntry (([(1, 9, 1), (2, 10, 1), (5, 13, 1), (6, 14, 1), (9, 1, 1), (10, 2, 1), (13, 5, 1),
      (14, 6, 1)] : List (ℕ × ℕ × ZMod 2)).map fun e => (7, e)) 7 b c := by
  decide

/-- The brackets of `e_α` for `α = (0, 1, 0, 0)`, at the index 3, with all basis elements of
`L(𝔽_2^4, ω)` over `𝔽_2`, entries `(b, c, v)`. -/
example : ∀ b c : Fin (2 ^ (2 * 2) - 1),
    SymplecticBlockLieAlgebras.tensor 2 2 (ZMod 2) ⟨3, by decide⟩ b c =
    tableEntry (([(0, 4, 1), (2, 6, 1), (4, 0, 1), (6, 2, 1), (8, 12, 1), (10, 14, 1), (12, 8, 1),
      (14, 10, 1)] : List (ℕ × ℕ × ZMod 2)).map fun e => (3, e)) 3 b c := by
  decide

/-- The brackets of `e_α` for `α = (1, 1, 1, 0)`, at the index 13, with all basis elements of
`L(𝔽_2^4, ω)` over `𝔽_2`, entries `(b, c, v)`. -/
example : ∀ b c : Fin (2 ^ (2 * 2) - 1),
    SymplecticBlockLieAlgebras.tensor 2 2 (ZMod 2) ⟨13, by decide⟩ b c =
    tableEntry (([(0, 14, 1), (1, 11, 1), (4, 10, 1), (5, 7, 1), (7, 5, 1), (10, 4, 1), (11, 1, 1),
      (14, 0, 1)] : List (ℕ × ℕ × ZMod 2)).map fun e => (13, e)) 13 b c := by
  decide

/-- A bracket in `L(𝔽_2^4, ω)` over `𝔽_2`. -/
example : StructAlg.equivFun (symplecticBlockLieBracket 2 2 (ZMod 2)
    (StructAlg.equivFun.symm ![1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1])
    (StructAlg.equivFun.symm ![0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0])) =
      ![1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1] := by
  decide

end Catalogue.Tests.SymplecticBlockLieAlgebras
