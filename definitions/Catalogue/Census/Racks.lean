import Catalogue.Census.Racks1
import Catalogue.Census.Racks2
import Catalogue.Census.Racks3
import Catalogue.Census.Racks4
import Catalogue.Census.Racks5

/-! The racks of order at most seven: F000457. The census has 2535 rows: the main list, in increasing
order of the invariant `qinvariant`, in the parts `Racks1` to `Racks5`. Each row is the least table
of a class (the least row-major sequence of entries among the relabellings of the elements), stored
in the bytes of one number as in `Census.TableRow`, with `x ▷ y` the entry in row `x` and column
`y`. The invariant takes distinct values on the 2535 rows of the main list, so they are pairwise
non-isomorphic. The checks are that every stored byte is an entry of its table, every right
translation is a bijection, and the operation is right self-distributive, the axioms of a rack. -/

namespace Catalogue.Census.Racks

open Catalogue.Census

/-- The main list of rows, in increasing order of the invariant. -/
def mainRows : List TableRow := Racks1.rows ++ Racks2.rows ++ Racks3.rows ++ Racks4.rows ++
    Racks5.rows

/-- All rows of the census. -/
def rows : List TableRow := mainRows

/-- The census has 2535 rows. -/
theorem rows_length : rows.length = 2535 := by
  simp only [rows, mainRows, List.length_append, Racks1.rows_length, Racks2.rows_length,
      Racks3.rows_length, Racks4.rows_length, Racks5.rows_length]

/-- The invariant takes pairwise distinct values on the main list. -/
theorem invariant_nodup : (mainRows.map qinvariant).Nodup := by
  refine nodup_map_of_ascendingOn (b := 0) ?_
  simp only [mainRows, ascendingOn_append, lastOn_append, Racks1.rows_ascending, Racks1.rows_last,
      Racks2.rows_ascending, Racks2.rows_last, Racks3.rows_ascending, Racks3.rows_last,
      Racks4.rows_ascending, Racks4.rows_last, Racks5.rows_ascending, Bool.and_self]

/-- Every row passes `TableRow.checkRack`. -/
theorem rows_check : ∀ r ∈ rows, TableRow.checkRack r = true := by
  have h : rows.all TableRow.checkRack = true := by
    simp only [rows, mainRows, List.all_append, Racks1.rows_check, Racks2.rows_check,
        Racks3.rows_check, Racks4.rows_check, Racks5.rows_check, Bool.and_self]
  simpa only [List.all_eq_true] using h

/-- Every row is the table of a rack. -/
theorem rows_isRack : ∀ r ∈ rows, Catalogue.Properties.IsRack r.table.Carrier := fun r h => TableRow.isRack r (rows_check r h)

end Catalogue.Census.Racks
