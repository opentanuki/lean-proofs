import OpenTanuki.Structures.TableChecks

/-! The exceptional complex reflection groups `G4` to `G37` of Shephard and Todd: F000441.

Each row records the Shephard-Todd number, the rank, the order, the degrees of the basic
invariants, the number of reflections, and the number of reflecting hyperplanes of one group. The
groups are too large to be given as tables, with orders up to 696,729,600, so the theorems are
properties of the table rather than of the groups: the product of the degrees is the order and the
sum of the degrees minus one is the number of reflections, as the theorem of Shephard and Todd
requires of a reflection group, there is one degree for each dimension, and the rows are pairwise
distinct by their order, degrees, and number of hyperplanes. -/

namespace Catalogue.Census.ExceptionalReflectionGroups

/-- One row of the census of exceptional complex reflection groups. -/
structure Row where
  /-- The number `k` of the group `G_k` in the list of Shephard and Todd. -/
  number : ℕ
  /-- The dimension of the reflection representation. -/
  rank : ℕ
  /-- The order of the group. -/
  order : ℕ
  /-- The degrees of the basic invariants, in increasing order. -/
  degrees : List ℕ
  /-- The number of reflections. -/
  reflections : ℕ
  /-- The number of reflecting hyperplanes. -/
  hyperplanes : ℕ
  deriving DecidableEq

/-- The rows for `G4`, ..., `G37`. -/
def rows : List Row := [
  ⟨4, 2, 24, [4, 6], 8, 4⟩,
  ⟨5, 2, 72, [6, 12], 16, 8⟩,
  ⟨6, 2, 48, [4, 12], 14, 10⟩,
  ⟨7, 2, 144, [12, 12], 22, 14⟩,
  ⟨8, 2, 96, [8, 12], 18, 6⟩,
  ⟨9, 2, 192, [8, 24], 30, 18⟩,
  ⟨10, 2, 288, [12, 24], 34, 14⟩,
  ⟨11, 2, 576, [24, 24], 46, 26⟩,
  ⟨12, 2, 48, [6, 8], 12, 12⟩,
  ⟨13, 2, 96, [8, 12], 18, 18⟩,
  ⟨14, 2, 144, [6, 24], 28, 20⟩,
  ⟨15, 2, 288, [12, 24], 34, 26⟩,
  ⟨16, 2, 600, [20, 30], 48, 12⟩,
  ⟨17, 2, 1200, [20, 60], 78, 42⟩,
  ⟨18, 2, 1800, [30, 60], 88, 32⟩,
  ⟨19, 2, 3600, [60, 60], 118, 62⟩,
  ⟨20, 2, 360, [12, 30], 40, 20⟩,
  ⟨21, 2, 720, [12, 60], 70, 50⟩,
  ⟨22, 2, 240, [12, 20], 30, 30⟩,
  ⟨23, 3, 120, [2, 6, 10], 15, 15⟩,
  ⟨24, 3, 336, [4, 6, 14], 21, 21⟩,
  ⟨25, 3, 648, [6, 9, 12], 24, 12⟩,
  ⟨26, 3, 1296, [6, 12, 18], 33, 21⟩,
  ⟨27, 3, 2160, [6, 12, 30], 45, 45⟩,
  ⟨28, 4, 1152, [2, 6, 8, 12], 24, 24⟩,
  ⟨29, 4, 7680, [4, 8, 12, 20], 40, 40⟩,
  ⟨30, 4, 14400, [2, 12, 20, 30], 60, 60⟩,
  ⟨31, 4, 46080, [8, 12, 20, 24], 60, 60⟩,
  ⟨32, 4, 155520, [12, 18, 24, 30], 80, 40⟩,
  ⟨33, 5, 51840, [4, 6, 10, 12, 18], 45, 45⟩,
  ⟨34, 6, 39191040, [6, 12, 18, 24, 30, 42], 126, 126⟩,
  ⟨35, 6, 51840, [2, 5, 6, 8, 9, 12], 36, 36⟩,
  ⟨36, 7, 2903040, [2, 6, 8, 10, 12, 14, 18], 63, 63⟩,
  ⟨37, 8, 696729600, [2, 8, 12, 14, 18, 20, 24, 30], 120, 120⟩]

/-- The number of rows. -/
theorem rows_length : rows.length = 34 := by decide

/-- In every row the degrees multiply to the order, the degrees minus one add up to the number of
reflections, and there is one degree for each dimension. -/
theorem rows_degrees : ∀ r ∈ rows, r.degrees.foldl (· * ·) 1 = r.order ∧
    (r.degrees.map (· - 1)).sum = r.reflections ∧ r.degrees.length = r.rank := by
  decide +kernel

/-- The rows are pairwise distinct by their order, degrees, and number of hyperplanes. -/
theorem rows_invariants_nodup :
    (rows.map fun r => (r.order, r.degrees, r.hyperplanes)).Nodup := by
  decide +kernel

end Catalogue.Census.ExceptionalReflectionGroups
