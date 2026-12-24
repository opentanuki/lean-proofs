import Catalogue.Census.InverseSemigroups1
import Catalogue.Census.InverseSemigroups2
import Catalogue.Census.InverseSemigroups3
import Catalogue.Census.InverseSemigroups4
import Catalogue.Census.InverseSemigroups5

/-! The inverse semigroups of order at most seven: F000455. The 1195 rows are the inverse semigroups of
orders 1 to 7 up to isomorphism, each by the table of `SmallSemigroup(n, i)` of Smallsemi, the GAP
library of small semigroups by Distler and Mitchell, with its elements numbered from `0`. Each table
is stored in the bytes of one number `W` (`Census.TableRow`), the entry in row `i` and column `j` of
a table of order `n` being byte `n i + j` counted from the least significant byte. The rows are
listed in increasing order of `invariant true`, an invariant under isomorphism and anti-isomorphism,
with the Smallsemi identifier of each row in a comment. The invariant takes distinct values on the
rows, so the rows are pairwise neither isomorphic nor anti-isomorphic. The parts
`InverseSemigroups1` to `InverseSemigroups5` check that every stored byte is an entry of its table,
every table is associative, and every element `x` has exactly one `y` with `xyx = x` and `yxy = y`,
the table of an inverse semigroup. -/

namespace Catalogue.Census.InverseSemigroups

open Catalogue.Census

/-- The tables of the inverse semigroups of order at most seven, in increasing order of the invariant. -/
def rows : List TableRow := InverseSemigroups1.rows ++ InverseSemigroups2.rows ++
    InverseSemigroups3.rows ++ InverseSemigroups4.rows ++ InverseSemigroups5.rows

/-- The census has 1195 rows. -/
theorem rows_length : rows.length = 1195 := by
  simp only [rows, List.length_append, InverseSemigroups1.rows_length,
      InverseSemigroups2.rows_length, InverseSemigroups3.rows_length,
      InverseSemigroups4.rows_length, InverseSemigroups5.rows_length]

/-- The invariant under isomorphism and anti-isomorphism takes pairwise distinct values on the rows. -/
theorem invariant_nodup : (rows.map (invariant true)).Nodup := by
  refine nodup_map_of_ascendingBy (b := 0) ?_
  simp only [rows, ascendingBy_append, lastBy_append, InverseSemigroups1.rows_ascending,
      InverseSemigroups1.rows_last, InverseSemigroups2.rows_ascending, InverseSemigroups2.rows_last,
      InverseSemigroups3.rows_ascending, InverseSemigroups3.rows_last,
      InverseSemigroups4.rows_ascending, InverseSemigroups4.rows_last,
      InverseSemigroups5.rows_ascending, Bool.and_self]

/-- The rows are pairwise distinct. -/
theorem rows_nodup : rows.Nodup := invariant_nodup.of_map _

/-- Every row passes `TableRow.checkInverseSemigroup`. -/
theorem rows_checkInverseSemigroup : ∀ r ∈ rows, r.checkInverseSemigroup = true := by
  have h : rows.all TableRow.checkInverseSemigroup = true := by
    simp only [rows, List.all_append, InverseSemigroups1.rows_check, InverseSemigroups2.rows_check,
        InverseSemigroups3.rows_check, InverseSemigroups4.rows_check, InverseSemigroups5.rows_check,
        Bool.and_self]
  simpa only [List.all_eq_true] using h

/-- Every row is associative, the table of a semigroup. -/
theorem rows_checkAssociative : ∀ r ∈ rows, r.checkAssociative = true := fun r h => by
  have h := rows_checkInverseSemigroup r h
  simp only [TableRow.checkInverseSemigroup, TableRow.checkSemigroup, Bool.and_eq_true_iff] at h
  exact h.1.2

/-- Every row is the table of an inverse semigroup. -/
theorem rows_isInverseSemigroup (r : TableRow) (h : r ∈ rows) :
    @IsInverseSemigroup r.table.Carrier (r.semigroup (rows_checkAssociative r h)) := by
  have h' := rows_checkInverseSemigroup r h
  simp only [TableRow.checkInverseSemigroup, Bool.and_eq_true_iff] at h'
  exact r.isInverseSemigroup _ h'.2

end Catalogue.Census.InverseSemigroups
