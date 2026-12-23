import Catalogue.TwistedDrinfeldDoubles
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

/-! Checks of the twisted Drinfeld double definitions against the records O000276, M000526, M000840,
M000841, M000842, and M000843 for a nonabelian group. The group is `S_3`, enumerated as `1, (0 1 2), (0 2 1), (0 1), (0 2), (1 2)`, with the cocycle
`ω(a, b, c) := -1` when `a`, `b`, `c` are all odd and `1` otherwise (the pullback along the sign of
the nontrivial cocycle of `ℤ/2`), over `ZMod 5`. The tables were computed outside Lean from the
record's formulas, with `(fg)(x) = f(g(x))`, and the product was checked there to be associative. -/

namespace Catalogue.Tests.TwistedDrinfeldDoublesS3

open Catalogue OpenTanuki MvPolynomial Module HopfQuiverLocal

private instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- The elements of `S_3` in the order of the enumeration. -/
private def s3 : Fin 6 → Equiv.Perm (Fin 3) :=
  ![1, finRotate 3, finRotate 3 * finRotate 3, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2]

/-- The position of an element of `S_3` in the enumeration. -/
private def s3Index (g : Equiv.Perm (Fin 3)) : Fin 6 :=
  ((List.finRange 6).find? fun i => s3 i = g).getD 0

/-- The enumeration of `S_3`. -/
private def e3 : Fin 6 ≃ Equiv.Perm (Fin 3) where
  toFun := s3
  invFun := s3Index
  left_inv := by decide
  right_inv := by decide

/-- The cocycle on `S_3`, nontrivial on triples of odd permutations. -/
private def ω3 (a b c : Equiv.Perm (Fin 3)) : (ZMod 5)ˣ :=
  if 3 ≤ (e3.symm a : ℕ) ∧ 3 ≤ (e3.symm b : ℕ) ∧ 3 ≤ (e3.symm c : ℕ) then -1 else 1

/-- The structure constants of `D^ω(S_3)`, computed outside Lean: the entry `(a, b)` is the pair `(c, v)` of the
only index `c` with a nonzero coefficient `v` in the product of the basis elements `a` and `b`, or
`(0, 0)` when the product is zero. -/
private def tableS3 : List (List (ℕ × ℕ)) := [[(0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (6, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (12, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (18, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (24, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (30, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (1, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (7, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (13, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (20, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (26, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (32, 1), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (2, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (8, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (14, 1), (0, 0), (0, 0), (0, 0), (0, 0), (19, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (25, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (31, 1), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (3, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (10, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (17, 1), (0, 0), (0, 0), (0, 0), (21, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (29, 1), (0, 0), (0, 0), (0, 0), (0, 0), (34, 1), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (4, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (11, 1), (0, 0), (0, 0), (0, 0), (15, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (23, 1), (0, 0), (0, 0), (0, 0), (0, 0), (28, 1), (0, 0), (0, 0), (0, 0), (0, 0), (33, 1), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5, 1), (0, 0), (0, 0), (0, 0), (9, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (16, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (22, 1), (0, 0), (0, 0), (0, 0), (0, 0), (27, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (35, 1)], [(6, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (12, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (24, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (30, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (18, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (7, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (13, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (26, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (32, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (20, 1), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (8, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (14, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1), (0, 0), (0, 0), (0, 0), (0, 0), (25, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (31, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (19, 1), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (9, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (16, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5, 1), (0, 0), (0, 0), (0, 0), (27, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (35, 1), (0, 0), (0, 0), (0, 0), (0, 0), (22, 1), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (10, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (17, 1), (0, 0), (0, 0), (0, 0), (3, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (29, 1), (0, 0), (0, 0), (0, 0), (0, 0), (34, 1), (0, 0), (0, 0), (0, 0), (0, 0), (21, 1), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (11, 1), (0, 0), (0, 0), (0, 0), (15, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (28, 1), (0, 0), (0, 0), (0, 0), (0, 0), (33, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (23, 1)], [(12, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (6, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (30, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (18, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (24, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (13, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (7, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (32, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (20, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (26, 1), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (14, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (8, 1), (0, 0), (0, 0), (0, 0), (0, 0), (31, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (19, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (25, 1), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (15, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (11, 1), (0, 0), (0, 0), (0, 0), (33, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (23, 1), (0, 0), (0, 0), (0, 0), (0, 0), (28, 1), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (16, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5, 1), (0, 0), (0, 0), (0, 0), (9, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (35, 1), (0, 0), (0, 0), (0, 0), (0, 0), (22, 1), (0, 0), (0, 0), (0, 0), (0, 0), (27, 1), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (17, 1), (0, 0), (0, 0), (0, 0), (3, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (10, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (34, 1), (0, 0), (0, 0), (0, 0), (0, 0), (21, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (29, 1)], [(18, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (30, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (24, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (12, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (6, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (19, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (31, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (25, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (14, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (8, 1), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (20, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (32, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (26, 1), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (13, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (7, 1), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (21, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (34, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (29, 1), (0, 0), (0, 0), (0, 0), (3, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (17, 4), (0, 0), (0, 0), (0, 0), (0, 0), (10, 4), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (22, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (35, 1), (0, 0), (0, 0), (0, 0), (27, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5, 4), (0, 0), (0, 0), (0, 0), (0, 0), (16, 4), (0, 0), (0, 0), (0, 0), (0, 0), (9, 4), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (23, 1), (0, 0), (0, 0), (0, 0), (33, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (28, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, 4), (0, 0), (0, 0), (0, 0), (0, 0), (15, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (11, 4)], [(24, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (18, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (30, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (6, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (12, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (25, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (19, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (31, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (8, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (14, 1), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (26, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (20, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (32, 1), (0, 0), (0, 0), (0, 0), (0, 0), (7, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (13, 1), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (27, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (22, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (35, 1), (0, 0), (0, 0), (0, 0), (9, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5, 4), (0, 0), (0, 0), (0, 0), (0, 0), (16, 4), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (28, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (23, 1), (0, 0), (0, 0), (0, 0), (33, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (11, 4), (0, 0), (0, 0), (0, 0), (0, 0), (4, 4), (0, 0), (0, 0), (0, 0), (0, 0), (15, 4), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (29, 1), (0, 0), (0, 0), (0, 0), (21, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (34, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (10, 4), (0, 0), (0, 0), (0, 0), (0, 0), (3, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (17, 4)], [(30, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (24, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (18, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (12, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (6, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (31, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (25, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (19, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (14, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (8, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (32, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (26, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (20, 1), (0, 0), (0, 0), (0, 0), (0, 0), (13, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (7, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (33, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (28, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (23, 1), (0, 0), (0, 0), (0, 0), (15, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (11, 4), (0, 0), (0, 0), (0, 0), (0, 0), (4, 4), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (34, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (29, 1), (0, 0), (0, 0), (0, 0), (21, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (17, 4), (0, 0), (0, 0), (0, 0), (0, 0), (10, 4), (0, 0), (0, 0), (0, 0), (0, 0), (3, 4), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (35, 1), (0, 0), (0, 0), (0, 0), (27, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (22, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (16, 4), (0, 0), (0, 0), (0, 0), (0, 0), (9, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5, 4)]]

/-- The coefficients of `Δ` for `S_3`, computed outside Lean: the entry `(a, b)` is the pair `(c, v)` of the
only index `c` with a nonzero coefficient `v` at `b ⊗ c` in `Δ` of the basis element `a`, or `(0, 0)`. -/
private def comulS3 : List (List (ℕ × ℕ)) := [[(0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(1, 1), (0, 1), (2, 1), (5, 1), (3, 1), (4, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (3, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(3, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(4, 1), (3, 1), (5, 1), (2, 1), (0, 1), (1, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (6, 1), (8, 1), (7, 1), (9, 1), (10, 1), (11, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (7, 1), (6, 1), (8, 1), (11, 1), (9, 1), (10, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (8, 1), (7, 1), (6, 1), (10, 1), (11, 1), (9, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (9, 1), (11, 1), (10, 1), (6, 1), (7, 1), (8, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (10, 1), (9, 1), (11, 1), (8, 1), (6, 1), (7, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (11, 1), (10, 1), (9, 1), (7, 1), (8, 1), (6, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (12, 1), (14, 1), (13, 1), (15, 1), (16, 1), (17, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (13, 1), (12, 1), (14, 1), (17, 1), (15, 1), (16, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (14, 1), (13, 1), (12, 1), (16, 1), (17, 1), (15, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (15, 1), (17, 1), (16, 1), (12, 1), (13, 1), (14, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (16, 1), (15, 1), (17, 1), (14, 1), (12, 1), (13, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (17, 1), (16, 1), (15, 1), (13, 1), (14, 1), (12, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (18, 1), (20, 1), (19, 1), (21, 4), (22, 4), (23, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (19, 1), (18, 1), (20, 1), (23, 4), (21, 4), (22, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (20, 1), (19, 1), (18, 1), (22, 4), (23, 4), (21, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (21, 1), (23, 1), (22, 1), (18, 1), (19, 1), (20, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (22, 1), (21, 1), (23, 1), (20, 1), (18, 1), (19, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (23, 1), (22, 1), (21, 1), (19, 1), (20, 1), (18, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (24, 1), (26, 1), (25, 1), (27, 4), (28, 4), (29, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (25, 1), (24, 1), (26, 1), (29, 4), (27, 4), (28, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (26, 1), (25, 1), (24, 1), (28, 4), (29, 4), (27, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (27, 1), (29, 1), (28, 1), (24, 1), (25, 1), (26, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (28, 1), (27, 1), (29, 1), (26, 1), (24, 1), (25, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (29, 1), (28, 1), (27, 1), (25, 1), (26, 1), (24, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (30, 1), (32, 1), (31, 1), (33, 4), (34, 4), (35, 4)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (31, 1), (30, 1), (32, 1), (35, 4), (33, 4), (34, 4)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (32, 1), (31, 1), (30, 1), (34, 4), (35, 4), (33, 4)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (33, 1), (35, 1), (34, 1), (30, 1), (31, 1), (32, 1)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (34, 1), (33, 1), (35, 1), (32, 1), (30, 1), (31, 1)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (35, 1), (34, 1), (33, 1), (31, 1), (32, 1), (30, 1)]]

/-- The antipode for `S_3`, computed outside Lean: the entry `a` is the pair `(k, v)` with `S` of the basis
element `a` equal to `v` times the basis element `k`. -/
private def antiS3 : List (ℕ × ℕ) := [(0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (12, 1), (14, 1), (13, 1), (17, 1), (15, 1), (16, 1), (6, 1), (8, 1), (7, 1), (10, 1), (11, 1), (9, 1), (18, 1), (19, 1), (20, 1), (21, 1), (23, 1), (22, 1), (24, 1), (25, 1), (26, 1), (29, 1), (28, 1), (27, 1), (30, 1), (31, 1), (32, 1), (34, 1), (33, 1), (35, 1)]

example : ∀ b c : Fin 36, TwistedDrinfeldDoubles.tensor _ 6 e3 (ZMod 5) ω3 0 b c =
    (let t := (tableS3.getD 0 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  decide +kernel

example : ∀ b c : Fin 36, TwistedDrinfeldDoubles.tensor _ 6 e3 (ZMod 5) ω3 1 b c =
    (let t := (tableS3.getD 1 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  decide +kernel

example : ∀ b c : Fin 36, TwistedDrinfeldDoubles.tensor _ 6 e3 (ZMod 5) ω3 2 b c =
    (let t := (tableS3.getD 2 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  decide +kernel

example : ∀ b c : Fin 36, TwistedDrinfeldDoubles.tensor _ 6 e3 (ZMod 5) ω3 3 b c =
    (let t := (tableS3.getD 3 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  decide +kernel

example : ∀ b c : Fin 36, TwistedDrinfeldDoubles.tensor _ 6 e3 (ZMod 5) ω3 4 b c =
    (let t := (tableS3.getD 4 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  decide +kernel

example : ∀ b c : Fin 36, TwistedDrinfeldDoubles.tensor _ 6 e3 (ZMod 5) ω3 5 b c =
    (let t := (tableS3.getD 5 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  decide +kernel

example : ∀ b c : Fin 36, TwistedDrinfeldDoubles.tensor _ 6 e3 (ZMod 5) ω3 6 b c =
    (let t := (tableS3.getD 6 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  decide +kernel

example : ∀ b c : Fin 36, TwistedDrinfeldDoubles.tensor _ 6 e3 (ZMod 5) ω3 7 b c =
    (let t := (tableS3.getD 7 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  decide +kernel

example : ∀ b c : Fin 36, TwistedDrinfeldDoubles.tensor _ 6 e3 (ZMod 5) ω3 8 b c =
    (let t := (tableS3.getD 8 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  decide +kernel

example : ∀ b c : Fin 36, TwistedDrinfeldDoubles.tensor _ 6 e3 (ZMod 5) ω3 9 b c =
    (let t := (tableS3.getD 9 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  decide +kernel

example : ∀ b c : Fin 36, TwistedDrinfeldDoubles.tensor _ 6 e3 (ZMod 5) ω3 10 b c =
    (let t := (tableS3.getD 10 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  decide +kernel

example : ∀ b c : Fin 36, TwistedDrinfeldDoubles.tensor _ 6 e3 (ZMod 5) ω3 11 b c =
    (let t := (tableS3.getD 11 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  decide +kernel

example : ∀ b c : Fin 36, TwistedDrinfeldDoubles.tensor _ 6 e3 (ZMod 5) ω3 12 b c =
    (let t := (tableS3.getD 12 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  decide +kernel

example : ∀ b c : Fin 36, TwistedDrinfeldDoubles.tensor _ 6 e3 (ZMod 5) ω3 13 b c =
    (let t := (tableS3.getD 13 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  decide +kernel

example : ∀ b c : Fin 36, TwistedDrinfeldDoubles.tensor _ 6 e3 (ZMod 5) ω3 14 b c =
    (let t := (tableS3.getD 14 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  decide +kernel

example : ∀ b c : Fin 36, TwistedDrinfeldDoubles.tensor _ 6 e3 (ZMod 5) ω3 15 b c =
    (let t := (tableS3.getD 15 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  decide +kernel

example : ∀ b c : Fin 36, TwistedDrinfeldDoubles.tensor _ 6 e3 (ZMod 5) ω3 16 b c =
    (let t := (tableS3.getD 16 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  decide +kernel

example : ∀ b c : Fin 36, TwistedDrinfeldDoubles.tensor _ 6 e3 (ZMod 5) ω3 17 b c =
    (let t := (tableS3.getD 17 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  decide +kernel

example : ∀ b c : Fin 36, TwistedDrinfeldDoubles.tensor _ 6 e3 (ZMod 5) ω3 18 b c =
    (let t := (tableS3.getD 18 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  decide +kernel

example : ∀ b c : Fin 36, TwistedDrinfeldDoubles.tensor _ 6 e3 (ZMod 5) ω3 19 b c =
    (let t := (tableS3.getD 19 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  decide +kernel

example : ∀ b c : Fin 36, TwistedDrinfeldDoubles.tensor _ 6 e3 (ZMod 5) ω3 20 b c =
    (let t := (tableS3.getD 20 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  decide +kernel

example : ∀ b c : Fin 36, TwistedDrinfeldDoubles.tensor _ 6 e3 (ZMod 5) ω3 21 b c =
    (let t := (tableS3.getD 21 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  decide +kernel

example : ∀ b c : Fin 36, TwistedDrinfeldDoubles.tensor _ 6 e3 (ZMod 5) ω3 22 b c =
    (let t := (tableS3.getD 22 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  decide +kernel

example : ∀ b c : Fin 36, TwistedDrinfeldDoubles.tensor _ 6 e3 (ZMod 5) ω3 23 b c =
    (let t := (tableS3.getD 23 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  decide +kernel

example : ∀ b c : Fin 36, TwistedDrinfeldDoubles.tensor _ 6 e3 (ZMod 5) ω3 24 b c =
    (let t := (tableS3.getD 24 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  decide +kernel

example : ∀ b c : Fin 36, TwistedDrinfeldDoubles.tensor _ 6 e3 (ZMod 5) ω3 25 b c =
    (let t := (tableS3.getD 25 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  decide +kernel

example : ∀ b c : Fin 36, TwistedDrinfeldDoubles.tensor _ 6 e3 (ZMod 5) ω3 26 b c =
    (let t := (tableS3.getD 26 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  decide +kernel

example : ∀ b c : Fin 36, TwistedDrinfeldDoubles.tensor _ 6 e3 (ZMod 5) ω3 27 b c =
    (let t := (tableS3.getD 27 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  decide +kernel

example : ∀ b c : Fin 36, TwistedDrinfeldDoubles.tensor _ 6 e3 (ZMod 5) ω3 28 b c =
    (let t := (tableS3.getD 28 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  decide +kernel

example : ∀ b c : Fin 36, TwistedDrinfeldDoubles.tensor _ 6 e3 (ZMod 5) ω3 29 b c =
    (let t := (tableS3.getD 29 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  decide +kernel

example : ∀ b c : Fin 36, TwistedDrinfeldDoubles.tensor _ 6 e3 (ZMod 5) ω3 30 b c =
    (let t := (tableS3.getD 30 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  decide +kernel

example : ∀ b c : Fin 36, TwistedDrinfeldDoubles.tensor _ 6 e3 (ZMod 5) ω3 31 b c =
    (let t := (tableS3.getD 31 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  decide +kernel

example : ∀ b c : Fin 36, TwistedDrinfeldDoubles.tensor _ 6 e3 (ZMod 5) ω3 32 b c =
    (let t := (tableS3.getD 32 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  decide +kernel

example : ∀ b c : Fin 36, TwistedDrinfeldDoubles.tensor _ 6 e3 (ZMod 5) ω3 33 b c =
    (let t := (tableS3.getD 33 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  decide +kernel

example : ∀ b c : Fin 36, TwistedDrinfeldDoubles.tensor _ 6 e3 (ZMod 5) ω3 34 b c =
    (let t := (tableS3.getD 34 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  decide +kernel

example : ∀ b c : Fin 36, TwistedDrinfeldDoubles.tensor _ 6 e3 (ZMod 5) ω3 35 b c =
    (let t := (tableS3.getD 35 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  decide +kernel

example : ∀ b c : Fin 36, (tensorSquareBasis (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3)).repr
    (twistedDrinfeldDoubleComultiplication _ 6 e3 (ZMod 5) ω3 (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3 0))
      (finProdFinEquiv (b, c)) =
      (let t := (comulS3.getD 0 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  intro b c
  rw [twistedDrinfeldDoubleComultiplication, tensorSquareMap_repr]
  revert b c
  decide +kernel

example : ∀ b c : Fin 36, (tensorSquareBasis (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3)).repr
    (twistedDrinfeldDoubleComultiplication _ 6 e3 (ZMod 5) ω3 (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3 1))
      (finProdFinEquiv (b, c)) =
      (let t := (comulS3.getD 1 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  intro b c
  rw [twistedDrinfeldDoubleComultiplication, tensorSquareMap_repr]
  revert b c
  decide +kernel

example : ∀ b c : Fin 36, (tensorSquareBasis (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3)).repr
    (twistedDrinfeldDoubleComultiplication _ 6 e3 (ZMod 5) ω3 (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3 2))
      (finProdFinEquiv (b, c)) =
      (let t := (comulS3.getD 2 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  intro b c
  rw [twistedDrinfeldDoubleComultiplication, tensorSquareMap_repr]
  revert b c
  decide +kernel

example : ∀ b c : Fin 36, (tensorSquareBasis (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3)).repr
    (twistedDrinfeldDoubleComultiplication _ 6 e3 (ZMod 5) ω3 (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3 3))
      (finProdFinEquiv (b, c)) =
      (let t := (comulS3.getD 3 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  intro b c
  rw [twistedDrinfeldDoubleComultiplication, tensorSquareMap_repr]
  revert b c
  decide +kernel

example : ∀ b c : Fin 36, (tensorSquareBasis (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3)).repr
    (twistedDrinfeldDoubleComultiplication _ 6 e3 (ZMod 5) ω3 (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3 4))
      (finProdFinEquiv (b, c)) =
      (let t := (comulS3.getD 4 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  intro b c
  rw [twistedDrinfeldDoubleComultiplication, tensorSquareMap_repr]
  revert b c
  decide +kernel

example : ∀ b c : Fin 36, (tensorSquareBasis (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3)).repr
    (twistedDrinfeldDoubleComultiplication _ 6 e3 (ZMod 5) ω3 (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3 5))
      (finProdFinEquiv (b, c)) =
      (let t := (comulS3.getD 5 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  intro b c
  rw [twistedDrinfeldDoubleComultiplication, tensorSquareMap_repr]
  revert b c
  decide +kernel

example : ∀ b c : Fin 36, (tensorSquareBasis (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3)).repr
    (twistedDrinfeldDoubleComultiplication _ 6 e3 (ZMod 5) ω3 (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3 6))
      (finProdFinEquiv (b, c)) =
      (let t := (comulS3.getD 6 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  intro b c
  rw [twistedDrinfeldDoubleComultiplication, tensorSquareMap_repr]
  revert b c
  decide +kernel

example : ∀ b c : Fin 36, (tensorSquareBasis (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3)).repr
    (twistedDrinfeldDoubleComultiplication _ 6 e3 (ZMod 5) ω3 (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3 7))
      (finProdFinEquiv (b, c)) =
      (let t := (comulS3.getD 7 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  intro b c
  rw [twistedDrinfeldDoubleComultiplication, tensorSquareMap_repr]
  revert b c
  decide +kernel

example : ∀ b c : Fin 36, (tensorSquareBasis (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3)).repr
    (twistedDrinfeldDoubleComultiplication _ 6 e3 (ZMod 5) ω3 (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3 8))
      (finProdFinEquiv (b, c)) =
      (let t := (comulS3.getD 8 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  intro b c
  rw [twistedDrinfeldDoubleComultiplication, tensorSquareMap_repr]
  revert b c
  decide +kernel

example : ∀ b c : Fin 36, (tensorSquareBasis (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3)).repr
    (twistedDrinfeldDoubleComultiplication _ 6 e3 (ZMod 5) ω3 (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3 9))
      (finProdFinEquiv (b, c)) =
      (let t := (comulS3.getD 9 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  intro b c
  rw [twistedDrinfeldDoubleComultiplication, tensorSquareMap_repr]
  revert b c
  decide +kernel

example : ∀ b c : Fin 36, (tensorSquareBasis (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3)).repr
    (twistedDrinfeldDoubleComultiplication _ 6 e3 (ZMod 5) ω3 (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3 10))
      (finProdFinEquiv (b, c)) =
      (let t := (comulS3.getD 10 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  intro b c
  rw [twistedDrinfeldDoubleComultiplication, tensorSquareMap_repr]
  revert b c
  decide +kernel

example : ∀ b c : Fin 36, (tensorSquareBasis (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3)).repr
    (twistedDrinfeldDoubleComultiplication _ 6 e3 (ZMod 5) ω3 (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3 11))
      (finProdFinEquiv (b, c)) =
      (let t := (comulS3.getD 11 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  intro b c
  rw [twistedDrinfeldDoubleComultiplication, tensorSquareMap_repr]
  revert b c
  decide +kernel

example : ∀ b c : Fin 36, (tensorSquareBasis (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3)).repr
    (twistedDrinfeldDoubleComultiplication _ 6 e3 (ZMod 5) ω3 (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3 12))
      (finProdFinEquiv (b, c)) =
      (let t := (comulS3.getD 12 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  intro b c
  rw [twistedDrinfeldDoubleComultiplication, tensorSquareMap_repr]
  revert b c
  decide +kernel

example : ∀ b c : Fin 36, (tensorSquareBasis (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3)).repr
    (twistedDrinfeldDoubleComultiplication _ 6 e3 (ZMod 5) ω3 (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3 13))
      (finProdFinEquiv (b, c)) =
      (let t := (comulS3.getD 13 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  intro b c
  rw [twistedDrinfeldDoubleComultiplication, tensorSquareMap_repr]
  revert b c
  decide +kernel

example : ∀ b c : Fin 36, (tensorSquareBasis (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3)).repr
    (twistedDrinfeldDoubleComultiplication _ 6 e3 (ZMod 5) ω3 (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3 14))
      (finProdFinEquiv (b, c)) =
      (let t := (comulS3.getD 14 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  intro b c
  rw [twistedDrinfeldDoubleComultiplication, tensorSquareMap_repr]
  revert b c
  decide +kernel

example : ∀ b c : Fin 36, (tensorSquareBasis (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3)).repr
    (twistedDrinfeldDoubleComultiplication _ 6 e3 (ZMod 5) ω3 (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3 15))
      (finProdFinEquiv (b, c)) =
      (let t := (comulS3.getD 15 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  intro b c
  rw [twistedDrinfeldDoubleComultiplication, tensorSquareMap_repr]
  revert b c
  decide +kernel

example : ∀ b c : Fin 36, (tensorSquareBasis (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3)).repr
    (twistedDrinfeldDoubleComultiplication _ 6 e3 (ZMod 5) ω3 (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3 16))
      (finProdFinEquiv (b, c)) =
      (let t := (comulS3.getD 16 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  intro b c
  rw [twistedDrinfeldDoubleComultiplication, tensorSquareMap_repr]
  revert b c
  decide +kernel

example : ∀ b c : Fin 36, (tensorSquareBasis (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3)).repr
    (twistedDrinfeldDoubleComultiplication _ 6 e3 (ZMod 5) ω3 (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3 17))
      (finProdFinEquiv (b, c)) =
      (let t := (comulS3.getD 17 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  intro b c
  rw [twistedDrinfeldDoubleComultiplication, tensorSquareMap_repr]
  revert b c
  decide +kernel

example : ∀ b c : Fin 36, (tensorSquareBasis (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3)).repr
    (twistedDrinfeldDoubleComultiplication _ 6 e3 (ZMod 5) ω3 (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3 18))
      (finProdFinEquiv (b, c)) =
      (let t := (comulS3.getD 18 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  intro b c
  rw [twistedDrinfeldDoubleComultiplication, tensorSquareMap_repr]
  revert b c
  decide +kernel

example : ∀ b c : Fin 36, (tensorSquareBasis (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3)).repr
    (twistedDrinfeldDoubleComultiplication _ 6 e3 (ZMod 5) ω3 (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3 19))
      (finProdFinEquiv (b, c)) =
      (let t := (comulS3.getD 19 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  intro b c
  rw [twistedDrinfeldDoubleComultiplication, tensorSquareMap_repr]
  revert b c
  decide +kernel

example : ∀ b c : Fin 36, (tensorSquareBasis (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3)).repr
    (twistedDrinfeldDoubleComultiplication _ 6 e3 (ZMod 5) ω3 (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3 20))
      (finProdFinEquiv (b, c)) =
      (let t := (comulS3.getD 20 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  intro b c
  rw [twistedDrinfeldDoubleComultiplication, tensorSquareMap_repr]
  revert b c
  decide +kernel

example : ∀ b c : Fin 36, (tensorSquareBasis (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3)).repr
    (twistedDrinfeldDoubleComultiplication _ 6 e3 (ZMod 5) ω3 (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3 21))
      (finProdFinEquiv (b, c)) =
      (let t := (comulS3.getD 21 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  intro b c
  rw [twistedDrinfeldDoubleComultiplication, tensorSquareMap_repr]
  revert b c
  decide +kernel

example : ∀ b c : Fin 36, (tensorSquareBasis (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3)).repr
    (twistedDrinfeldDoubleComultiplication _ 6 e3 (ZMod 5) ω3 (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3 22))
      (finProdFinEquiv (b, c)) =
      (let t := (comulS3.getD 22 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  intro b c
  rw [twistedDrinfeldDoubleComultiplication, tensorSquareMap_repr]
  revert b c
  decide +kernel

example : ∀ b c : Fin 36, (tensorSquareBasis (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3)).repr
    (twistedDrinfeldDoubleComultiplication _ 6 e3 (ZMod 5) ω3 (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3 23))
      (finProdFinEquiv (b, c)) =
      (let t := (comulS3.getD 23 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  intro b c
  rw [twistedDrinfeldDoubleComultiplication, tensorSquareMap_repr]
  revert b c
  decide +kernel

example : ∀ b c : Fin 36, (tensorSquareBasis (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3)).repr
    (twistedDrinfeldDoubleComultiplication _ 6 e3 (ZMod 5) ω3 (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3 24))
      (finProdFinEquiv (b, c)) =
      (let t := (comulS3.getD 24 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  intro b c
  rw [twistedDrinfeldDoubleComultiplication, tensorSquareMap_repr]
  revert b c
  decide +kernel

example : ∀ b c : Fin 36, (tensorSquareBasis (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3)).repr
    (twistedDrinfeldDoubleComultiplication _ 6 e3 (ZMod 5) ω3 (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3 25))
      (finProdFinEquiv (b, c)) =
      (let t := (comulS3.getD 25 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  intro b c
  rw [twistedDrinfeldDoubleComultiplication, tensorSquareMap_repr]
  revert b c
  decide +kernel

example : ∀ b c : Fin 36, (tensorSquareBasis (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3)).repr
    (twistedDrinfeldDoubleComultiplication _ 6 e3 (ZMod 5) ω3 (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3 26))
      (finProdFinEquiv (b, c)) =
      (let t := (comulS3.getD 26 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  intro b c
  rw [twistedDrinfeldDoubleComultiplication, tensorSquareMap_repr]
  revert b c
  decide +kernel

example : ∀ b c : Fin 36, (tensorSquareBasis (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3)).repr
    (twistedDrinfeldDoubleComultiplication _ 6 e3 (ZMod 5) ω3 (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3 27))
      (finProdFinEquiv (b, c)) =
      (let t := (comulS3.getD 27 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  intro b c
  rw [twistedDrinfeldDoubleComultiplication, tensorSquareMap_repr]
  revert b c
  decide +kernel

example : ∀ b c : Fin 36, (tensorSquareBasis (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3)).repr
    (twistedDrinfeldDoubleComultiplication _ 6 e3 (ZMod 5) ω3 (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3 28))
      (finProdFinEquiv (b, c)) =
      (let t := (comulS3.getD 28 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  intro b c
  rw [twistedDrinfeldDoubleComultiplication, tensorSquareMap_repr]
  revert b c
  decide +kernel

example : ∀ b c : Fin 36, (tensorSquareBasis (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3)).repr
    (twistedDrinfeldDoubleComultiplication _ 6 e3 (ZMod 5) ω3 (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3 29))
      (finProdFinEquiv (b, c)) =
      (let t := (comulS3.getD 29 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  intro b c
  rw [twistedDrinfeldDoubleComultiplication, tensorSquareMap_repr]
  revert b c
  decide +kernel

example : ∀ b c : Fin 36, (tensorSquareBasis (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3)).repr
    (twistedDrinfeldDoubleComultiplication _ 6 e3 (ZMod 5) ω3 (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3 30))
      (finProdFinEquiv (b, c)) =
      (let t := (comulS3.getD 30 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  intro b c
  rw [twistedDrinfeldDoubleComultiplication, tensorSquareMap_repr]
  revert b c
  decide +kernel

example : ∀ b c : Fin 36, (tensorSquareBasis (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3)).repr
    (twistedDrinfeldDoubleComultiplication _ 6 e3 (ZMod 5) ω3 (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3 31))
      (finProdFinEquiv (b, c)) =
      (let t := (comulS3.getD 31 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  intro b c
  rw [twistedDrinfeldDoubleComultiplication, tensorSquareMap_repr]
  revert b c
  decide +kernel

example : ∀ b c : Fin 36, (tensorSquareBasis (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3)).repr
    (twistedDrinfeldDoubleComultiplication _ 6 e3 (ZMod 5) ω3 (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3 32))
      (finProdFinEquiv (b, c)) =
      (let t := (comulS3.getD 32 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  intro b c
  rw [twistedDrinfeldDoubleComultiplication, tensorSquareMap_repr]
  revert b c
  decide +kernel

example : ∀ b c : Fin 36, (tensorSquareBasis (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3)).repr
    (twistedDrinfeldDoubleComultiplication _ 6 e3 (ZMod 5) ω3 (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3 33))
      (finProdFinEquiv (b, c)) =
      (let t := (comulS3.getD 33 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  intro b c
  rw [twistedDrinfeldDoubleComultiplication, tensorSquareMap_repr]
  revert b c
  decide +kernel

example : ∀ b c : Fin 36, (tensorSquareBasis (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3)).repr
    (twistedDrinfeldDoubleComultiplication _ 6 e3 (ZMod 5) ω3 (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3 34))
      (finProdFinEquiv (b, c)) =
      (let t := (comulS3.getD 34 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  intro b c
  rw [twistedDrinfeldDoubleComultiplication, tensorSquareMap_repr]
  revert b c
  decide +kernel

example : ∀ b c : Fin 36, (tensorSquareBasis (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3)).repr
    (twistedDrinfeldDoubleComultiplication _ 6 e3 (ZMod 5) ω3 (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3 35))
      (finProdFinEquiv (b, c)) =
      (let t := (comulS3.getD 35 []).getD b (0, 0); if (c : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  intro b c
  rw [twistedDrinfeldDoubleComultiplication, tensorSquareMap_repr]
  revert b c
  decide +kernel

example : ∀ a k : Fin 36, (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3).repr
    (twistedDrinfeldDoubleAntipode _ 6 e3 (ZMod 5) ω3 (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3 a)) k =
      (let t := antiS3.getD a (0, 0); if (k : ℕ) = t.1 then (t.2 : ZMod 5) else 0) := by
  intro a k
  rw [twistedDrinfeldDoubleAntipode, Basis.constr_basis, map_smul, Basis.repr_self, Finsupp.smul_apply,
    Finsupp.single_apply]
  revert a k
  decide +kernel

/-! The commutator `[⟨(0 1 2), 1⟩, ⟨(0 1), 1⟩] = ⟨(0 2), 1⟩ - ⟨(1 2), 1⟩` (indices `6`, `18`, `24`, `30`), and the
square of a sample element, computed outside Lean. -/

example : ∀ k, (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3).repr (twistedDrinfeldDoubleCommutator _ 6 e3 (ZMod 5) ω3
    (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3 6) (TwistedDrinfeldDoubles.basis _ 6 e3 (ZMod 5) ω3 18)) k =
      if k = 24 then 1 else if k = 30 then -1 else 0 := by
  intro k
  rw [twistedDrinfeldDoubleCommutator, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.mul_apply',
    LinearMap.flip_apply, LinearMap.mul_apply', map_sub, Finsupp.sub_apply, TwistedDrinfeldDoubles.basis,
    StructAlg.basis_repr, StructAlg.basis_repr, StructAlg.basis_mul_basis_apply, StructAlg.basis_mul_basis_apply]
  revert k
  decide +kernel

example : ∀ o : Fin 36, MvPolynomial.eval (![3, 0, 2, 4, 1, 3, 0, 2, 4, 1, 3, 0, 2, 4, 1, 3, 0, 2, 4, 1, 3, 0, 2, 4, 1, 3, 0, 2, 4, 1, 3, 0, 2, 4, 1, 3] : Fin 36 → ZMod 5)
    (twistedDrinfeldDoubleSquaring _ 6 e3 (ZMod 5) ω3 o) = (![0, 4, 0, 1, 2, 2, 3, 2, 3, 3, 4, 4, 1, 0, 1, 1, 2, 2, 2, 1, 2, 0, 0, 2, 0, 4, 0, 3, 3, 0, 3, 2, 3, 1, 1, 3] : Fin 36 → ZMod 5) o := by
  intro o
  rw [twistedDrinfeldDoubleSquaring, TwistedDrinfeldDoubles.basis,
    eval_diagonalPolynomial_structAlg (T := TwistedDrinfeldDoubles.tensor _ 6 e3 (ZMod 5) ω3)
      (![3, 0, 2, 4, 1, 3, 0, 2, 4, 1, 3, 0, 2, 4, 1, 3, 0, 2, 4, 1, 3, 0, 2, 4, 1, 3, 0, 2, 4, 1, 3, 0, 2, 4, 1, 3] : Fin 36 → ZMod 5)]
  revert o
  decide +kernel

end Catalogue.Tests.TwistedDrinfeldDoublesS3
