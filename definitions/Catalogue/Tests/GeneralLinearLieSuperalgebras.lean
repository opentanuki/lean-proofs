import Catalogue.GeneralLinearLieSuperalgebras
import Catalogue.Tests.Support.LeibnizNilpotent
import Mathlib.Algebra.Field.ZMod

/-! Checks of the definitions of the general linear Lie superalgebras against the records O000218
and M000468, with values computed outside Lean by solving for the coordinates of the
supercommutators `[E_a, E_b] = E_a E_b - (-1)^{|E_a||E_b|} E_b E_a` of matrix units: all structure
constants of `𝔤𝔩(1|1)` and `𝔤𝔩(1|2)`, and a supercommutator at a sample point. -/

namespace Catalogue.Tests.GeneralLinearLieSuperalgebras

open Catalogue OpenTanuki MvPolynomial Module

/-- The structure constants of `𝔤𝔩(1|1)`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 4, GeneralLinearLieSuperalgebras.tensor 1 1 ℤ a b c =
    tableEntry [(0, 1, 1, 1), (0, 2, 2, -1), (1, 0, 1, -1), (1, 2, 0, 1), (1, 2, 3, 1), (1, 3, 1, 1),
      (2, 0, 2, 1), (2, 1, 0, 1), (2, 1, 3, 1), (2, 3, 2, -1), (3, 1, 1, -1), (3, 2, 2, 1)] a b c := by
  decide

/-- The structure constants of `𝔤𝔩(1|2)`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 9, GeneralLinearLieSuperalgebras.tensor 1 2 ℤ a b c =
    tableEntry [(0, 1, 1, 1), (0, 2, 2, 1), (0, 3, 3, -1), (0, 6, 6, -1), (1, 0, 1, -1), (1, 3, 0, 1),
      (1, 3, 4, 1), (1, 4, 1, 1), (1, 5, 2, 1), (1, 6, 7, 1), (2, 0, 2, -1), (2, 3, 5, 1),
      (2, 6, 0, 1), (2, 6, 8, 1), (2, 7, 1, 1), (2, 8, 2, 1), (3, 0, 3, 1), (3, 1, 0, 1),
      (3, 1, 4, 1), (3, 2, 5, 1), (3, 4, 3, -1), (3, 7, 6, -1), (4, 1, 1, -1), (4, 3, 3, 1),
      (4, 5, 5, 1), (4, 7, 7, -1), (5, 1, 2, -1), (5, 4, 5, -1), (5, 6, 3, 1), (5, 7, 4, 1),
      (5, 7, 8, -1), (5, 8, 5, 1), (6, 0, 6, 1), (6, 1, 7, 1), (6, 2, 0, 1), (6, 2, 8, 1),
      (6, 5, 3, -1), (6, 8, 6, -1), (7, 2, 1, -1), (7, 3, 6, 1), (7, 4, 7, 1), (7, 5, 4, -1),
      (7, 5, 8, 1), (7, 8, 7, -1), (8, 2, 2, -1), (8, 5, 5, -1), (8, 6, 6, 1), (8, 7, 7, 1)] a b c := by
  decide

/-- The field with seven elements. -/
instance : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-- A supercommutator in `𝔤𝔩(1|1)` over the field with seven elements. -/
example : StructAlg.equivFun (generalLinearLieSuperbracket 1 1 (ZMod 7)
    (StructAlg.equivFun.symm ![1, 2, 3, 4]) (StructAlg.equivFun.symm ![3, 1, 4, 5])) = ![4, 1, 6, 4] := by
  decide

end Catalogue.Tests.GeneralLinearLieSuperalgebras
