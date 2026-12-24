import Catalogue.Census.Magmas1
import Catalogue.Census.Magmas2
import Catalogue.Census.Magmas3

/-! The magmas of order at most three: F000452. The 3341 rows are the magmas of orders 1 to 3 up to
isomorphism, each by its least table, the least row-major sequence of entries among the relabellings
of its elements. Each table is stored in the bytes of one number `W` (`Census.TableRow`), the entry
in row `i` and column `j` of a table of order `n` being byte `n i + j` counted from the least
significant byte. The rows are listed in increasing order of `invariant false`, an invariant under
isomorphism. The invariant takes distinct values on the rows, so the rows are pairwise
non-isomorphic. The parts `Magmas1` to `Magmas3` check that every stored byte is an entry of its
table (a magma has no further axiom). -/

namespace Catalogue.Census.Magmas

open Catalogue.Census

/-- The tables of the magmas of order at most three, in increasing order of the invariant. -/
def rows : List TableRow := Magmas1.rows ++ Magmas2.rows ++ Magmas3.rows

/-- The census has 3341 rows. -/
theorem rows_length : rows.length = 3341 := by
  simp only [rows, List.length_append, Magmas1.rows_length, Magmas2.rows_length,
      Magmas3.rows_length]

/-- The invariant under isomorphism takes pairwise distinct values on the rows. -/
theorem invariant_nodup : (rows.map (invariant false)).Nodup := by
  refine nodup_map_of_ascendingBy (b := 0) ?_
  simp only [rows, ascendingBy_append, lastBy_append, Magmas1.rows_ascending, Magmas1.rows_last,
      Magmas2.rows_ascending, Magmas2.rows_last, Magmas3.rows_ascending, Bool.and_self]

/-- The rows are pairwise distinct. -/
theorem rows_nodup : rows.Nodup := invariant_nodup.of_map _

/-- Every row passes `TableRow.checkBytes`. -/
theorem rows_checkBytes : ∀ r ∈ rows, r.checkBytes = true := by
  have h : rows.all TableRow.checkBytes = true := by
    simp only [rows, List.all_append, Magmas1.rows_check, Magmas2.rows_check, Magmas3.rows_check,
        Bool.and_self]
  simpa only [List.all_eq_true] using h

end Catalogue.Census.Magmas
