import Catalogue.Census.ConnectedQuandles1
import Catalogue.Census.ConnectedQuandles2
import Catalogue.Census.ConnectedQuandles3
import Catalogue.Census.ConnectedQuandles4
import Catalogue.Census.ConnectedQuandles5
import Catalogue.Census.ConnectedQuandles6
import Catalogue.Census.ConnectedQuandles7
import Catalogue.Census.ConnectedQuandles8
import Catalogue.Census.ConnectedQuandles9
import Catalogue.Census.ConnectedQuandles10
import Catalogue.Census.ConnectedQuandles11
import Catalogue.Census.ConnectedQuandles12
import Catalogue.Census.ConnectedQuandles13
import Catalogue.Census.ConnectedQuandlesExtra

/-! The connected quandles of order less than 48: F000458. The census has 791 rows: the main list, in
increasing order of the invariant `ConnectedRow.invariant`, in the parts `ConnectedQuandles1` to
`ConnectedQuandles13`, and the rows of `ConnectedQuandlesExtra`. Each row is the quandle
`SmallQuandle(n, i)` of RIG, the GAP package of Vendramin for racks and quandles, with its elements
numbered from `0` and its operation transposed to the right-handed convention `x ▷ y` of the
catalogue (`Census.ConnectedRow`), with the RIG identifier in a comment. The invariant takes
distinct values on the 774 rows of the main list, so they are pairwise non-isomorphic; the 17 rows
of `ConnectedQuandlesExtra` share their values with rows of the main list, which its docstring
names. The checks are that every row passes `ConnectedRow.check`, which makes it a connected
quandle. -/

namespace Catalogue.Census.ConnectedQuandles

open Catalogue.Census

/-- The main list of rows, in increasing order of the invariant. -/
def mainRows : List ConnectedRow := ConnectedQuandles1.rows ++ ConnectedQuandles2.rows ++
    ConnectedQuandles3.rows ++ ConnectedQuandles4.rows ++ ConnectedQuandles5.rows ++
    ConnectedQuandles6.rows ++ ConnectedQuandles7.rows ++ ConnectedQuandles8.rows ++
    ConnectedQuandles9.rows ++ ConnectedQuandles10.rows ++ ConnectedQuandles11.rows ++
    ConnectedQuandles12.rows ++ ConnectedQuandles13.rows

/-- All rows of the census. -/
def rows : List ConnectedRow := mainRows ++ ConnectedQuandlesExtra.rows

/-- The census has 791 rows. -/
theorem rows_length : rows.length = 791 := by
  simp only [rows, mainRows, List.length_append, ConnectedQuandles1.rows_length,
      ConnectedQuandles2.rows_length, ConnectedQuandles3.rows_length,
      ConnectedQuandles4.rows_length, ConnectedQuandles5.rows_length,
      ConnectedQuandles6.rows_length, ConnectedQuandles7.rows_length,
      ConnectedQuandles8.rows_length, ConnectedQuandles9.rows_length,
      ConnectedQuandles10.rows_length, ConnectedQuandles11.rows_length,
      ConnectedQuandles12.rows_length, ConnectedQuandles13.rows_length,
      ConnectedQuandlesExtra.rows_length]

/-- The invariant takes pairwise distinct values on the main list. -/
theorem invariant_nodup : (mainRows.map ConnectedRow.invariant).Nodup := by
  refine nodup_map_of_ascendingOn (b := 0) ?_
  simp only [mainRows, ascendingOn_append, lastOn_append, ConnectedQuandles1.rows_ascending,
      ConnectedQuandles1.rows_last, ConnectedQuandles2.rows_ascending, ConnectedQuandles2.rows_last,
      ConnectedQuandles3.rows_ascending, ConnectedQuandles3.rows_last,
      ConnectedQuandles4.rows_ascending, ConnectedQuandles4.rows_last,
      ConnectedQuandles5.rows_ascending, ConnectedQuandles5.rows_last,
      ConnectedQuandles6.rows_ascending, ConnectedQuandles6.rows_last,
      ConnectedQuandles7.rows_ascending, ConnectedQuandles7.rows_last,
      ConnectedQuandles8.rows_ascending, ConnectedQuandles8.rows_last,
      ConnectedQuandles9.rows_ascending, ConnectedQuandles9.rows_last,
      ConnectedQuandles10.rows_ascending, ConnectedQuandles10.rows_last,
      ConnectedQuandles11.rows_ascending, ConnectedQuandles11.rows_last,
      ConnectedQuandles12.rows_ascending, ConnectedQuandles12.rows_last,
      ConnectedQuandles13.rows_ascending, Bool.and_self]

/-- Every row passes `ConnectedRow.check`. -/
theorem rows_check : ∀ r ∈ rows, ConnectedRow.check r = true := by
  have h : rows.all ConnectedRow.check = true := by
    simp only [rows, mainRows, List.all_append, ConnectedQuandles1.rows_check,
        ConnectedQuandles2.rows_check, ConnectedQuandles3.rows_check, ConnectedQuandles4.rows_check,
        ConnectedQuandles5.rows_check, ConnectedQuandles6.rows_check, ConnectedQuandles7.rows_check,
        ConnectedQuandles8.rows_check, ConnectedQuandles9.rows_check,
        ConnectedQuandles10.rows_check, ConnectedQuandles11.rows_check,
        ConnectedQuandles12.rows_check, ConnectedQuandles13.rows_check,
        ConnectedQuandlesExtra.rows_check, Bool.and_self]
  simpa only [List.all_eq_true] using h

/-- Every row is a connected quandle. -/
theorem rows_isConnectedQuandle : ∀ r ∈ rows, Catalogue.Properties.IsQuandle r.table.Carrier ∧ Catalogue.Properties.IsConnectedQuandle r.table.Carrier := fun r h =>
  ⟨ConnectedRow.isQuandle (rows_check r h), ConnectedRow.isConnectedQuandle (rows_check r h)⟩

end Catalogue.Census.ConnectedQuandles
