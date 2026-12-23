import Catalogue.SplitSimpleLieAlgebras
import Catalogue.SpecialLinearLieAlgebras

/-! Checks of the split simple Lie algebra definitions against the records O000202, M000452, and
M000702. The expected values come from an independent program written from the record's text: it
takes Bourbaki's simple roots as vectors in Euclidean space (plates I to IX), the root system as
their closure under the simple reflections, the positive roots ordered by height and then in
decreasing lexicographic order of their coordinates, and the constants `N_{β,γ}` from `N > 0` on
the extraspecial pairs and Carter's relations (Simple Groups of Lie Type, Theorem 4.1.2). The same
program checks, for every type up to `E_8`, the Jacobi identity, the record's relations
`[h_i, e_β] = ⟨β, α_i^∨⟩ e_β`, `[e_β, e_{-β}] = h_β`, and `|N_{β,γ}| = r + 1`, and that the order
of the positive roots of `F_4`, `B_6`, `C_6` is the regular ordering listed by Stekolshchik
(arXiv:2409.13552, eq. (3.16) and Table A.3).

The checks compare the Cartan matrices and squared lengths, the positive roots of `G_2`, `B_3`,
`C_3`, `F_4`, the dimensions of all types up to rank `8`, the full tables of brackets of basis
elements of `A_1`, `A_2`, `B_2`, `G_2`, `A_3`, `C_3`, sample brackets of `F_4` and `E_8`, the
structure constants of `A_1` and `A_2` with those of `sl_2` and `sl_3` of
`Catalogue.SpecialLinearLieAlgebras` under the matching of the bases, the bracket of two elements
of `𝔤_{G_2}(ℚ)`, and values of the Killing form. -/

namespace Catalogue.Tests.SplitSimpleLieAlgebras

open Catalogue Catalogue.SplitSimpleLieAlgebras

/-! ### Cartan matrices and root lengths -/

example : (List.range 3).map (fun i => (List.range 3).map (cartanMatrix (.A 3) i)) =
    [[2, -1, 0], [-1, 2, -1], [0, -1, 2]] := by
  decide +kernel

example : (List.range 3).map (squaredLength (.A 3)) = [2, 2, 2] := by
  decide +kernel

example : (List.range 4).map (fun i => (List.range 4).map (cartanMatrix (.B 4) i)) =
    [[2, -1, 0, 0], [-1, 2, -1, 0], [0, -1, 2, -2], [0, 0, -1, 2]] := by
  decide +kernel

example : (List.range 4).map (squaredLength (.B 4)) = [4, 4, 4, 2] := by
  decide +kernel

example : (List.range 4).map (fun i => (List.range 4).map (cartanMatrix (.C 4) i)) =
    [[2, -1, 0, 0], [-1, 2, -1, 0], [0, -1, 2, -1], [0, 0, -2, 2]] := by
  decide +kernel

example : (List.range 4).map (squaredLength (.C 4)) = [2, 2, 2, 4] := by
  decide +kernel

example : (List.range 5).map (fun i => (List.range 5).map (cartanMatrix (.D 5) i)) =
    [[2, -1, 0, 0, 0], [-1, 2, -1, 0, 0], [0, -1, 2, -1, -1], [0, 0, -1, 2, 0], [0, 0, -1, 0, 2]] := by
  decide +kernel

example : (List.range 5).map (squaredLength (.D 5)) = [2, 2, 2, 2, 2] := by
  decide +kernel

example : (List.range 6).map (fun i => (List.range 6).map (cartanMatrix .E6 i)) =
    [[2, 0, -1, 0, 0, 0], [0, 2, 0, -1, 0, 0], [-1, 0, 2, -1, 0, 0], [0, -1, -1, 2, -1, 0], [0, 0, 0, -1, 2, -1], [0, 0, 0, 0, -1, 2]] := by
  decide +kernel

example : (List.range 6).map (squaredLength .E6) = [2, 2, 2, 2, 2, 2] := by
  decide +kernel

example : (List.range 7).map (fun i => (List.range 7).map (cartanMatrix .E7 i)) =
    [[2, 0, -1, 0, 0, 0, 0], [0, 2, 0, -1, 0, 0, 0], [-1, 0, 2, -1, 0, 0, 0], [0, -1, -1, 2, -1, 0, 0], [0, 0, 0, -1, 2, -1, 0], [0, 0, 0, 0, -1, 2, -1], [0, 0, 0, 0, 0, -1, 2]] := by
  decide +kernel

example : (List.range 7).map (squaredLength .E7) = [2, 2, 2, 2, 2, 2, 2] := by
  decide +kernel

example : (List.range 8).map (fun i => (List.range 8).map (cartanMatrix .E8 i)) =
    [[2, 0, -1, 0, 0, 0, 0, 0], [0, 2, 0, -1, 0, 0, 0, 0], [-1, 0, 2, -1, 0, 0, 0, 0], [0, -1, -1, 2, -1, 0, 0, 0], [0, 0, 0, -1, 2, -1, 0, 0], [0, 0, 0, 0, -1, 2, -1, 0], [0, 0, 0, 0, 0, -1, 2, -1], [0, 0, 0, 0, 0, 0, -1, 2]] := by
  decide +kernel

example : (List.range 8).map (squaredLength .E8) = [2, 2, 2, 2, 2, 2, 2, 2] := by
  decide +kernel

example : (List.range 4).map (fun i => (List.range 4).map (cartanMatrix .F4 i)) =
    [[2, -1, 0, 0], [-1, 2, -2, 0], [0, -1, 2, -1], [0, 0, -1, 2]] := by
  decide +kernel

example : (List.range 4).map (squaredLength .F4) = [4, 4, 2, 2] := by
  decide +kernel

example : (List.range 2).map (fun i => (List.range 2).map (cartanMatrix .G2 i)) =
    [[2, -1], [-3, 2]] := by
  decide +kernel

example : (List.range 2).map (squaredLength .G2) = [2, 6] := by
  decide +kernel

/-! ### Positive roots in the order of the record -/

example : positiveRoots .G2 =
    [[1, 0], [0, 1], [1, 1], [2, 1], [3, 1], [3, 2]] := by
  decide +kernel

example : positiveRoots (.B 3) =
    [[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 1, 0], [0, 1, 1], [1, 1, 1], [0, 1, 2], [1, 1, 2], [1, 2, 2]] := by
  decide +kernel

example : positiveRoots (.C 3) =
    [[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 1, 0], [0, 1, 1], [1, 1, 1], [0, 2, 1], [1, 2, 1], [2, 2, 1]] := by
  decide +kernel

example : positiveRoots .F4 =
    [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 1, 0, 0], [0, 1, 1, 0], [0, 0, 1, 1], [1, 1, 1, 0], [0, 1, 2, 0], [0, 1, 1, 1], [1, 1, 2, 0], [1, 1, 1, 1], [0, 1, 2, 1], [1, 2, 2, 0], [1, 1, 2, 1], [0, 1, 2, 2], [1, 2, 2, 1], [1, 1, 2, 2], [1, 2, 3, 1], [1, 2, 2, 2], [1, 2, 3, 2], [1, 2, 4, 2], [1, 3, 4, 2], [2, 3, 4, 2]] := by
  decide +kernel

/-! ### Dimensions `l + |Φ|` -/

example : [dim (.A 1), dim (.A 2), dim (.A 3), dim (.A 4), dim (.A 5), dim (.A 6), dim (.A 7), dim (.A 8), dim (.B 2), dim (.B 3), dim (.B 4), dim (.B 5), dim (.B 6), dim (.B 7), dim (.B 8), dim (.C 3), dim (.C 4), dim (.C 5), dim (.C 6), dim (.C 7), dim (.C 8), dim (.D 4), dim (.D 5), dim (.D 6), dim (.D 7), dim (.D 8)] =
    [3, 8, 15, 24, 35, 48, 63, 80, 10, 21, 36, 55, 78, 105, 136, 21, 36, 55, 78, 105, 136, 28, 45, 66, 91, 120] := by
  decide +kernel

example : dim .E6 = 78 := by
  decide +kernel

example : dim .E7 = 133 := by
  decide +kernel

example : dim .E8 = 248 := by
  decide +kernel

example : dim .F4 = 52 := by
  decide +kernel

example : dim .G2 = 14 := by
  decide +kernel

/-! ### Full tables of brackets of basis elements

`tab` lists, for each pair of indices `(a, b)`, the bracket `[b_a, b_b]` as the list of its
nonzero coefficients `(index, coefficient)`. -/

/-- The brackets of basis elements of type `A_1` computed outside Lean. -/
def tableA1 : List (List (List (ℕ × ℤ))) :=
  [[[], [(1, 2)], [(2, -2)]],
    [[(1, -2)], [], [(0, 1)]],
    [[(2, 2)], [(0, -1)], []]]

example : ∀ a b : Fin 3, bracketBasis (.A 1) a b = SplitSimpleLie.tableEntry tableA1 a b := by
  decide +kernel

/-- The brackets of basis elements of type `A_2` computed outside Lean. -/
def tableA2 : List (List (List (ℕ × ℤ))) :=
  [[[], [], [(2, 2)], [(3, -1)], [(4, 1)], [(5, -2)], [(6, 1)], [(7, -1)]],
    [[], [], [(2, -1)], [(3, 2)], [(4, 1)], [(5, 1)], [(6, -2)], [(7, -1)]],
    [[(2, -2)], [(2, 1)], [], [(4, 1)], [], [(0, 1)], [], [(6, -1)]],
    [[(3, 1)], [(3, -2)], [(4, -1)], [], [], [], [(1, 1)], [(5, 1)]],
    [[(4, -1)], [(4, -1)], [], [], [], [(3, -1)], [(2, 1)], [(0, 1), (1, 1)]],
    [[(5, 2)], [(5, -1)], [(0, -1)], [], [(3, 1)], [], [(7, -1)], []],
    [[(6, -1)], [(6, 2)], [], [(1, -1)], [(2, -1)], [(7, 1)], [], []],
    [[(7, 1)], [(7, 1)], [(6, 1)], [(5, -1)], [(0, -1), (1, -1)], [], [], []]]

example : ∀ a b : Fin 8, bracketBasis (.A 2) a b = SplitSimpleLie.tableEntry tableA2 a b := by
  decide +kernel

/-- The brackets of basis elements of type `B_2` computed outside Lean. -/
def tableB2 : List (List (List (ℕ × ℤ))) :=
  [[[], [], [(2, 2)], [(3, -1)], [(4, 1)], [], [(6, -2)], [(7, 1)], [(8, -1)], []],
    [[], [], [(2, -2)], [(3, 2)], [], [(5, 2)], [(6, 2)], [(7, -2)], [], [(9, -2)]],
    [[(2, -2)], [(2, 2)], [], [(4, 1)], [], [], [(0, 1)], [], [(7, -1)], []],
    [[(3, 1)], [(3, -2)], [(4, -1)], [], [(5, 2)], [], [], [(1, 1)], [(6, 2)], [(8, -1)]],
    [[(4, -1)], [], [], [(5, -2)], [], [], [(3, -1)], [(2, 2)], [(0, 2), (1, 1)], [(7, 1)]],
    [[], [(5, -2)], [], [], [], [], [], [(4, -1)], [(3, 1)], [(0, 1), (1, 1)]],
    [[(6, 2)], [(6, -2)], [(0, -1)], [], [(3, 1)], [], [], [(8, -1)], [], []],
    [[(7, -1)], [(7, 2)], [], [(1, -1)], [(2, -2)], [(4, 1)], [(8, 1)], [], [(9, -2)], []],
    [[(8, 1)], [], [(7, 1)], [(6, -2)], [(0, -2), (1, -1)], [(3, -1)], [], [(9, 2)], [], []],
    [[], [(9, 2)], [], [(8, 1)], [(7, -1)], [(0, -1), (1, -1)], [], [], [], []]]

example : ∀ a b : Fin 10, bracketBasis (.B 2) a b = SplitSimpleLie.tableEntry tableB2 a b := by
  decide +kernel

/-- The brackets of basis elements of type `G_2` computed outside Lean. -/
def tableG2 : List (List (List (ℕ × ℤ))) :=
  [[[], [], [(2, 2)], [(3, -3)], [(4, -1)], [(5, 1)], [(6, 3)], [], [(8, -2)], [(9, 3)], [(10, 1)], [(11, -1)], [(12, -3)], []],
    [[], [], [(2, -1)], [(3, 2)], [(4, 1)], [], [(6, -1)], [(7, 1)], [(8, 1)], [(9, -2)], [(10, -1)], [], [(12, 1)], [(13, -1)]],
    [[(2, -2)], [(2, 1)], [], [(4, 1)], [(5, 2)], [(6, 3)], [], [], [(0, 1)], [], [(9, -3)], [(10, -2)], [(11, -1)], []],
    [[(3, 3)], [(3, -2)], [(4, -1)], [], [], [], [(7, 1)], [], [], [(1, 1)], [(8, 1)], [], [], [(12, -1)]],
    [[(4, 1)], [(4, -1)], [(5, -2)], [], [], [(7, -3)], [], [], [(3, -3)], [(2, 1)], [(0, 1), (1, 3)], [(8, 2)], [], [(11, 1)]],
    [[(5, -1)], [], [(6, -3)], [], [(7, 3)], [], [], [], [(4, -2)], [], [(2, 2)], [(0, 2), (1, 3)], [(8, 1)], [(10, -1)]],
    [[(6, -3)], [(6, 1)], [], [(7, -1)], [], [], [], [], [(5, -1)], [], [], [(2, 1)], [(0, 1), (1, 1)], [(9, 1)]],
    [[], [(7, -1)], [], [], [], [], [], [], [], [(6, -1)], [(5, 1)], [(4, -1)], [(3, 1)], [(0, 1), (1, 2)]],
    [[(8, 2)], [(8, -1)], [(0, -1)], [], [(3, 3)], [(4, 2)], [(5, 1)], [], [], [(10, -1)], [(11, -2)], [(12, -3)], [], []],
    [[(9, -3)], [(9, 2)], [], [(1, -1)], [(2, -1)], [], [], [(6, 1)], [(10, 1)], [], [], [], [(13, -1)], []],
    [[(10, -1)], [(10, 1)], [(9, 3)], [(8, -1)], [(0, -1), (1, -3)], [(2, -2)], [], [(5, -1)], [(11, 2)], [], [], [(13, 3)], [], []],
    [[(11, 1)], [], [(10, 2)], [], [(8, -2)], [(0, -2), (1, -3)], [(2, -1)], [(4, 1)], [(12, 3)], [], [(13, -3)], [], [], []],
    [[(12, 3)], [(12, -1)], [(11, 1)], [], [], [(8, -1)], [(0, -1), (1, -1)], [(3, -1)], [], [(13, 1)], [], [], [], []],
    [[], [(13, 1)], [], [(12, 1)], [(11, -1)], [(10, 1)], [(9, -1)], [(0, -1), (1, -2)], [], [], [], [], [], []]]

example : ∀ a b : Fin 14, bracketBasis .G2 a b = SplitSimpleLie.tableEntry tableG2 a b := by
  decide +kernel

/-- The brackets of basis elements of type `A_3` computed outside Lean. -/
def tableA3 : List (List (List (ℕ × ℤ))) :=
  [[[], [], [], [(3, 2)], [(4, -1)], [], [(6, 1)], [(7, -1)], [(8, 1)], [(9, -2)], [(10, 1)], [], [(12, -1)], [(13, 1)], [(14, -1)]],
    [[], [], [], [(3, -1)], [(4, 2)], [(5, -1)], [(6, 1)], [(7, 1)], [], [(9, 1)], [(10, -2)], [(11, 1)], [(12, -1)], [(13, -1)], []],
    [[], [], [], [], [(4, -1)], [(5, 2)], [(6, -1)], [(7, 1)], [(8, 1)], [], [(10, 1)], [(11, -2)], [(12, 1)], [(13, -1)], [(14, -1)]],
    [[(3, -2)], [(3, 1)], [], [], [(6, 1)], [], [], [(8, 1)], [], [(0, 1)], [], [], [(10, -1)], [], [(13, -1)]],
    [[(4, 1)], [(4, -2)], [(4, 1)], [(6, -1)], [], [(7, 1)], [], [], [], [], [(1, 1)], [], [(9, 1)], [(11, -1)], []],
    [[], [(5, 1)], [(5, -2)], [], [(7, -1)], [], [(8, -1)], [], [], [], [], [(2, 1)], [], [(10, 1)], [(12, 1)]],
    [[(6, -1)], [(6, -1)], [(6, 1)], [], [], [(8, 1)], [], [], [], [(4, -1)], [(3, 1)], [], [(0, 1), (1, 1)], [], [(11, -1)]],
    [[(7, 1)], [(7, -1)], [(7, -1)], [(8, -1)], [], [], [], [], [], [], [(5, -1)], [(4, 1)], [], [(1, 1), (2, 1)], [(9, 1)]],
    [[(8, -1)], [], [(8, -1)], [], [], [], [], [], [], [(7, -1)], [], [(6, 1)], [(5, -1)], [(3, 1)], [(0, 1), (1, 1), (2, 1)]],
    [[(9, 2)], [(9, -1)], [], [(0, -1)], [], [], [(4, 1)], [], [(7, 1)], [], [(12, -1)], [], [], [(14, -1)], []],
    [[(10, -1)], [(10, 2)], [(10, -1)], [], [(1, -1)], [], [(3, -1)], [(5, 1)], [], [(12, 1)], [], [(13, -1)], [], [], []],
    [[], [(11, -1)], [(11, 2)], [], [], [(2, -1)], [], [(4, -1)], [(6, -1)], [], [(13, 1)], [], [(14, 1)], [], []],
    [[(12, 1)], [(12, 1)], [(12, -1)], [(10, 1)], [(9, -1)], [], [(0, -1), (1, -1)], [], [(5, 1)], [], [], [(14, -1)], [], [], []],
    [[(13, -1)], [(13, 1)], [(13, 1)], [], [(11, 1)], [(10, -1)], [], [(1, -1), (2, -1)], [(3, -1)], [(14, 1)], [], [], [], [], []],
    [[(14, 1)], [], [(14, 1)], [(13, 1)], [], [(12, -1)], [(11, 1)], [(9, -1)], [(0, -1), (1, -1), (2, -1)], [], [], [], [], [], []]]

example : ∀ a b : Fin 15, bracketBasis (.A 3) a b = SplitSimpleLie.tableEntry tableA3 a b := by
  decide +kernel

/-- The brackets of basis elements of type `C_3` computed outside Lean. -/
def tableC3 : List (List (List (ℕ × ℤ))) :=
  [[[], [], [], [(3, 2)], [(4, -1)], [], [(6, 1)], [(7, -1)], [(8, 1)], [(9, -2)], [], [(11, 2)], [(12, -2)], [(13, 1)], [], [(15, -1)], [(16, 1)], [(17, -1)], [(18, 2)], [], [(20, -2)]],
    [[], [], [], [(3, -1)], [(4, 2)], [(5, -2)], [(6, 1)], [], [(8, -1)], [(9, 2)], [(10, 1)], [], [(12, 1)], [(13, -2)], [(14, 2)], [(15, -1)], [], [(17, 1)], [(18, -2)], [(19, -1)], []],
    [[], [], [], [], [(4, -1)], [(5, 2)], [(6, -1)], [(7, 1)], [(8, 1)], [], [], [], [], [(13, 1)], [(14, -2)], [(15, 1)], [(16, -1)], [(17, -1)], [], [], []],
    [[(3, -2)], [(3, 1)], [], [], [(6, 1)], [], [], [(8, 1)], [], [(10, 1)], [(11, 2)], [], [(0, 1)], [], [], [(13, -1)], [], [(16, -1)], [], [(18, -2)], [(19, -1)]],
    [[(4, 1)], [(4, -2)], [(4, 1)], [(6, -1)], [], [(7, 1)], [], [(9, 2)], [(10, 1)], [], [], [], [], [(1, 1)], [], [(12, 1)], [(14, -2)], [], [(16, -1)], [(17, -1)], []],
    [[], [(5, 2)], [(5, -2)], [], [(7, -1)], [], [(8, -1)], [], [], [], [], [], [], [], [(2, 1)], [], [(13, 1)], [(15, 1)], [], [], []],
    [[(6, -1)], [(6, -1)], [(6, 1)], [], [], [(8, 1)], [], [(10, 1)], [(11, 2)], [], [], [], [(4, -1)], [(3, 1)], [], [(0, 1), (1, 1)], [], [(14, -2)], [], [(16, -1)], [(17, -1)]],
    [[(7, 1)], [], [(7, -1)], [(8, -1)], [(9, -2)], [], [(10, -1)], [], [], [], [], [], [], [(5, -2)], [(4, 1)], [], [(1, 1), (2, 2)], [(12, 1)], [(13, 1)], [(15, 1)], []],
    [[(8, -1)], [(8, 1)], [(8, -1)], [], [(10, -1)], [], [(11, -2)], [], [], [], [], [], [(7, -1)], [], [(6, 1)], [(5, -2)], [(3, 1)], [(0, 1), (1, 1), (2, 2)], [], [(13, 1)], [(15, 1)]],
    [[(9, 2)], [(9, -2)], [], [(10, -1)], [], [], [], [], [], [], [], [], [], [(7, -1)], [], [], [(4, 1)], [], [(1, 1), (2, 1)], [(12, 1)], []],
    [[], [(10, -1)], [], [(11, -2)], [], [], [], [], [], [], [], [], [(9, -2)], [(8, -1)], [], [(7, -1)], [(6, 1)], [(4, 1)], [(3, 1)], [(0, 1), (1, 2), (2, 2)], [(12, 1)]],
    [[(11, -2)], [], [], [], [], [], [], [], [], [], [], [], [(10, -1)], [], [], [(8, -1)], [], [(6, 1)], [], [(3, 1)], [(0, 1), (1, 1), (2, 1)]],
    [[(12, 2)], [(12, -1)], [], [(0, -1)], [], [], [(4, 1)], [], [(7, 1)], [], [(9, 2)], [(10, 1)], [], [(15, -1)], [], [], [(17, -1)], [], [(19, -1)], [(20, -2)], []],
    [[(13, -1)], [(13, 2)], [(13, -1)], [], [(1, -1)], [], [(3, -1)], [(5, 2)], [], [(7, 1)], [(8, 1)], [], [(15, 1)], [], [(16, -1)], [], [(18, -2)], [(19, -1)], [], [], []],
    [[], [(14, -2)], [(14, 2)], [], [], [(2, -1)], [], [(4, -1)], [(6, -1)], [], [], [], [], [(16, 1)], [], [(17, 1)], [], [], [], [], []],
    [[(15, 1)], [(15, 1)], [(15, -1)], [(13, 1)], [(12, -1)], [], [(0, -1), (1, -1)], [], [(5, 2)], [], [(7, 1)], [(8, 1)], [], [], [(17, -1)], [], [(19, -1)], [(20, -2)], [], [], []],
    [[(16, -1)], [], [(16, 1)], [], [(14, 2)], [(13, -1)], [], [(1, -1), (2, -2)], [(3, -1)], [(4, -1)], [(6, -1)], [], [(17, 1)], [(18, 2)], [], [(19, 1)], [], [], [], [], []],
    [[(17, 1)], [(17, -1)], [(17, 1)], [(16, 1)], [], [(15, -1)], [(14, 2)], [(12, -1)], [(0, -1), (1, -1), (2, -2)], [], [(4, -1)], [(6, -1)], [], [(19, 1)], [], [(20, 2)], [], [], [], [], []],
    [[(18, -2)], [(18, 2)], [], [], [(16, 1)], [], [], [(13, -1)], [], [(1, -1), (2, -1)], [(3, -1)], [], [(19, 1)], [], [], [], [], [], [], [], []],
    [[], [(19, 1)], [], [(18, 2)], [(17, 1)], [], [(16, 1)], [(15, -1)], [(13, -1)], [(12, -1)], [(0, -1), (1, -2), (2, -2)], [(3, -1)], [(20, 2)], [], [], [], [], [], [], [], []],
    [[(20, 2)], [], [], [(19, 1)], [], [], [(17, 1)], [], [(15, -1)], [], [(12, -1)], [(0, -1), (1, -1), (2, -1)], [], [], [], [], [], [], [], [], []]]

example : ∀ a b : Fin 21, bracketBasis (.C 3) a b = SplitSimpleLie.tableEntry tableC3 a b := by
  decide +kernel

/-- The check of the Jacobi identity fails when the sign of `[e_{α_1}, e_{α_2}] = e_{α_1+α_2}` in
`A_2` is changed (in both orders of the factors), so it is not vacuous. -/
example : SplitSimpleLie.lieCheckWith 8 (fun a b =>
    if a = 2 ∧ b = 3 then [(4, -1)] else if a = 3 ∧ b = 2 then [(4, 1)]
    else SplitSimpleLie.tableEntry tableA2 a b) = false := by
  decide +kernel


/-! ### `A_1` and `A_2` against `sl_2` and `sl_3`

For `A_l` the Chevalley basis of the record is `h_i = E_ii - E_{i+1,i+1}`, `e_β = E_ij` and
`e_{-β} = E_ji` for `β = α_i + ⋯ + α_{j-1}`, so the basis `h, e, f` of `A_1` is the basis
`H_1, E_12, E_21` of `sl_2` and the basis of `A_2` is `H_1, H_2, E_12, E_23, E_13, E_21, E_32, E_31`. -/

/-- The index in the basis of `sl_2` (`E_12, E_21, H_1`) of the basis element `h, e, f` of `A_1`. -/
def toSl2 (a : Fin 3) : Fin (2 * 2 - 1) :=
  ⟨([2, 0, 1] : List ℕ).getD a 0 % 3, Nat.mod_lt _ (by decide)⟩

example : ∀ a b c : Fin 3,
    structureConstant (.A 1) a b c = OpenTanuki.Tensor.slBracket ℤ 2 (toSl2 a) (toSl2 b) (toSl2 c) := by
  decide +kernel

/-- The index in the basis of `sl_3` (`E_12, E_13, E_21, E_23, E_31, E_32, H_1, H_2`) of the
basis element `h_1, h_2, e_{α_1}, e_{α_2}, e_{α_1+α_2}, e_{-α_1}, e_{-α_2}, e_{-α_1-α_2}` of
`A_2`. -/
def toSl3 (a : Fin 8) : Fin (3 * 3 - 1) :=
  ⟨([6, 7, 0, 3, 1, 2, 5, 4] : List ℕ).getD a 0 % 8, Nat.mod_lt _ (by decide)⟩

example : ∀ a b c : Fin 8,
    structureConstant (.A 2) a b c = OpenTanuki.Tensor.slBracket ℤ 3 (toSl3 a) (toSl3 b) (toSl3 c) := by
  decide +kernel

/-- The matrices `h = diag(1, -1)`, `e = E_12`, `f = E_21` of `sl_2`. -/
def sl2Matrix : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ :=
  ![!![1, 0; 0, -1], !![0, 1; 0, 0], !![0, 0; 1, 0]]

/-- The structure constants of `A_1` are those of `h, e, f`: `[h, e] = 2e`, `[h, f] = -2f`,
`[e, f] = h`. -/
example : ∀ a b : Fin 3, ∑ c : Fin 3, structureConstant (.A 1) a b c • sl2Matrix c =
    sl2Matrix a * sl2Matrix b - sl2Matrix b * sl2Matrix a := by
  decide +kernel

/-! ### Sample brackets of `F_4` and `E_8` -/

example : [bracketBasis .F4 4 26, bracketBasis .F4 11 13, bracketBasis .F4 14 13, bracketBasis .F4 27 28, bracketBasis .F4 34 18, bracketBasis .F4 27 51, bracketBasis .F4 40 16, bracketBasis .F4 2 16, bracketBasis .F4 51 0, bracketBasis .F4 27 4] =
    [[(27, 1)], [(20, -1)], [(22, -1)], [(26, -1)], [(11, 1)], [(0, 2), (1, 3), (2, 2), (3, 1)], [(1, -2), (2, -2), (3, -1)], [(16, 1)], [(51, 1)], []] := by
  decide +kernel

example : [bracketBasis .E8 15 126, bracketBasis .E8 32 35, bracketBasis .E8 50 37, bracketBasis .E8 127 135, bracketBasis .E8 149 54, bracketBasis .E8 127 247, bracketBasis .E8 188 68, bracketBasis .E8 7 68, bracketBasis .E8 247 7, bracketBasis .E8 127 8] =
    [[(127, 1)], [(62, -1)], [(79, 1)], [(126, -1)], [(31, -1)], [(0, 2), (1, 3), (2, 4), (3, 6), (4, 5), (5, 4), (6, 3), (7, 2)], [(1, -1), (2, -1), (3, -2), (4, -2), (5, -2), (6, -1)], [(68, -1)], [(247, 1)], []] := by
  decide +kernel

/-! ### The bracket -/

/-- A sample element of `𝔤_{G_2}(ℚ)`. -/
abbrev xG2 : SplitSimpleLieAlgebras .G2 ℚ :=
  StructAlg.equivFun.symm fun k => (([1, -2, 3, 0, 1, -1, 2, 1, 0, -3, 1, 2, -1, 1] : List ℤ).getD k 0 : ℚ)

/-- A sample element of `𝔤_{G_2}(ℚ)`. -/
abbrev yG2 : SplitSimpleLieAlgebras .G2 ℚ :=
  StructAlg.equivFun.symm fun k => (([2, 1, -1, 1, 0, 2, -2, 1, 3, 0, -1, 1, 2, -2] : List ℤ).getD k 0 : ℚ)

example : (StructAlg.equivFun (splitSimpleLieBracket .G2 ℚ xG2 yG2) : Fin (dim .G2) → ℚ) =
    fun k : Fin (dim .G2) => (([-3, -19, -9, -13, 11, -2, -8, -11, -11, 16, -23, 2, 4, 12] : List ℤ).getD k 0 : ℚ) := by
  decide +kernel

/-- The bracket map is the Lie bracket of the instance of `G_2`. -/
example (x y : SplitSimpleLieAlgebras .G2 ℚ) : splitSimpleLieBracket .G2 ℚ x y = ⁅x, y⁆ :=
  rfl

/-! ### The Killing form -/

example : ∀ a b : Fin (dim (.A 1)),
    splitSimpleLieKillingForm (.A 1) ℚ (basis (.A 1) ℚ a) (basis (.A 1) ℚ b) 0 =
      ((([[8, 0, 0], [0, 0, 4], [0, 4, 0]] : List (List ℤ)).getD a []).getD b 0 : ℚ) := by
  intro a b
  rw [splitSimpleLieKillingForm_basis]
  revert a b
  decide +kernel

example : splitSimpleLieKillingForm .G2 ℚ (basis .G2 ℚ ⟨0, by decide⟩) (basis .G2 ℚ ⟨0, by decide⟩) 0 =
    48 := by
  rw [splitSimpleLieKillingForm_basis]
  decide +kernel

example : splitSimpleLieKillingForm .G2 ℚ (basis .G2 ℚ ⟨0, by decide⟩) (basis .G2 ℚ ⟨1, by decide⟩) 0 =
    -24 := by
  rw [splitSimpleLieKillingForm_basis]
  decide +kernel

example : splitSimpleLieKillingForm .G2 ℚ (basis .G2 ℚ ⟨1, by decide⟩) (basis .G2 ℚ ⟨1, by decide⟩) 0 =
    16 := by
  rw [splitSimpleLieKillingForm_basis]
  decide +kernel

example : splitSimpleLieKillingForm .G2 ℚ (basis .G2 ℚ ⟨2, by decide⟩) (basis .G2 ℚ ⟨8, by decide⟩) 0 =
    24 := by
  rw [splitSimpleLieKillingForm_basis]
  decide +kernel

example : splitSimpleLieKillingForm .G2 ℚ (basis .G2 ℚ ⟨4, by decide⟩) (basis .G2 ℚ ⟨10, by decide⟩) 0 =
    24 := by
  rw [splitSimpleLieKillingForm_basis]
  decide +kernel

example : splitSimpleLieKillingForm .G2 ℚ (basis .G2 ℚ ⟨7, by decide⟩) (basis .G2 ℚ ⟨13, by decide⟩) 0 =
    8 := by
  rw [splitSimpleLieKillingForm_basis]
  decide +kernel

example : splitSimpleLieKillingForm .G2 ℚ (basis .G2 ℚ ⟨2, by decide⟩) (basis .G2 ℚ ⟨3, by decide⟩) 0 =
    0 := by
  rw [splitSimpleLieKillingForm_basis]
  decide +kernel

example : splitSimpleLieKillingForm (.A 2) ℚ
    (StructAlg.equivFun.symm fun k => (([1, 2, -1, 3, 2, -2, 1, 1] : List ℤ).getD k 0 : ℚ))
    (StructAlg.equivFun.symm fun k => (([2, -1, 1, 0, 3, 1, 1, -1] : List ℤ).getD k 0 : ℚ)) 0 = -12 := by
  rw [splitSimpleLieKillingForm_apply]
  decide +kernel

/-- For `A_1` the Killing form is Mathlib's `killingForm` of the Lie algebra. -/
example (x y : SplitSimpleLieAlgebras (.A 1) ℚ) :
    killingForm ℚ (SplitSimpleLieAlgebras (.A 1) ℚ) x y = splitSimpleLieKillingForm (.A 1) ℚ x y 0 :=
  splitSimpleLieKillingForm_eq_killingForm lieCheck_A1 x y

end Catalogue.Tests.SplitSimpleLieAlgebras
