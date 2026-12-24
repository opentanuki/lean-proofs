import Catalogue.Census.Quandles1
import Catalogue.Census.Quandles2
import Catalogue.Census.Quandles3
import Catalogue.Census.Quandles4
import Catalogue.Census.Quandles5
import Catalogue.Census.QuandlesExtra

/-! The quandles of order at most eight: F000456. The census has 1986 rows: the main list, in increasing
order of the invariant `qinvariant`, in the parts `Quandles1` to `Quandles5`, and the rows of
`QuandlesExtra`. Each row is the least table of a class (the least row-major sequence of entries
among the relabellings of the elements), stored in the bytes of one number as in `Census.TableRow`,
with `x ▷ y` the entry in row `x` and column `y`. The invariant takes distinct values on the 1963
rows of the main list, so they are pairwise non-isomorphic; the 23 rows of `QuandlesExtra` share
their values with rows of the main list, which its docstring names. The checks are that every stored
byte is an entry of its table, every right translation is a bijection, the operation is right
self-distributive, and `x ▷ x = x`, the axioms of a quandle. -/

namespace Catalogue.Census.Quandles

open Catalogue.Census

/-- The main list of rows, in increasing order of the invariant. -/
def mainRows : List TableRow := Quandles1.rows ++ Quandles2.rows ++ Quandles3.rows ++ Quandles4.rows
    ++ Quandles5.rows

/-- All rows of the census. -/
def rows : List TableRow := mainRows ++ QuandlesExtra.rows

/-- The census has 1986 rows. -/
theorem rows_length : rows.length = 1986 := by
  simp only [rows, mainRows, List.length_append, Quandles1.rows_length, Quandles2.rows_length,
      Quandles3.rows_length, Quandles4.rows_length, Quandles5.rows_length,
      QuandlesExtra.rows_length]

/-- The invariant takes pairwise distinct values on the main list. -/
theorem invariant_nodup : (mainRows.map qinvariant).Nodup := by
  refine nodup_map_of_ascendingOn (b := 0) ?_
  simp only [mainRows, ascendingOn_append, lastOn_append, Quandles1.rows_ascending,
      Quandles1.rows_last, Quandles2.rows_ascending, Quandles2.rows_last, Quandles3.rows_ascending,
      Quandles3.rows_last, Quandles4.rows_ascending, Quandles4.rows_last, Quandles5.rows_ascending,
      Bool.and_self]

/-- Every row passes `TableRow.checkQuandle`. -/
theorem rows_check : ∀ r ∈ rows, TableRow.checkQuandle r = true := by
  have h : rows.all TableRow.checkQuandle = true := by
    simp only [rows, mainRows, List.all_append, Quandles1.rows_check, Quandles2.rows_check,
        Quandles3.rows_check, Quandles4.rows_check, Quandles5.rows_check, QuandlesExtra.rows_check,
        Bool.and_self]
  simpa only [List.all_eq_true] using h

/-- Every row is the table of a quandle. -/
theorem rows_isQuandle : ∀ r ∈ rows, Catalogue.Properties.IsQuandle r.table.Carrier := fun r h => TableRow.isQuandle r (rows_check r h)

end Catalogue.Census.Quandles
