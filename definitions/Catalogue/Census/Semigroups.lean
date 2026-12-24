import Catalogue.Census.Semigroups1
import Catalogue.Census.Semigroups2
import Catalogue.Census.Semigroups3
import Catalogue.Census.Semigroups4

/-! The semigroups of order at most five: F000453. The 1309 rows are the semigroups of orders 1 to 5 up
to isomorphism and anti-isomorphism, each by the table of `SmallSemigroup(n, i)` of Smallsemi, the
GAP library of small semigroups by Distler and Mitchell, with its elements numbered from `0`. Each
table is stored in the bytes of one number `W` (`Census.TableRow`), the entry in row `i` and column
`j` of a table of order `n` being byte `n i + j` counted from the least significant byte. The rows
are listed in increasing order of `invariant true`, an invariant under isomorphism and
anti-isomorphism, with the Smallsemi identifier of each row in a comment. The invariant takes
distinct values on the rows, so the rows are pairwise neither isomorphic nor anti-isomorphic. The
parts `Semigroups1` to `Semigroups4` check that every stored byte is an entry of its table and every
table is associative, the table of a semigroup. -/

namespace Catalogue.Census.Semigroups

open Catalogue.Census

/-- The tables of the semigroups of order at most five, in increasing order of the invariant. -/
def rows : List TableRow := Semigroups1.rows ++ Semigroups2.rows ++ Semigroups3.rows ++
    Semigroups4.rows

/-- The census has 1309 rows. -/
theorem rows_length : rows.length = 1309 := by
  simp only [rows, List.length_append, Semigroups1.rows_length, Semigroups2.rows_length,
      Semigroups3.rows_length, Semigroups4.rows_length]

/-- The invariant under isomorphism and anti-isomorphism takes pairwise distinct values on the rows. -/
theorem invariant_nodup : (rows.map (invariant true)).Nodup := by
  refine nodup_map_of_ascendingBy (b := 0) ?_
  simp only [rows, ascendingBy_append, lastBy_append, Semigroups1.rows_ascending,
      Semigroups1.rows_last, Semigroups2.rows_ascending, Semigroups2.rows_last,
      Semigroups3.rows_ascending, Semigroups3.rows_last, Semigroups4.rows_ascending, Bool.and_self]

/-- The rows are pairwise distinct. -/
theorem rows_nodup : rows.Nodup := invariant_nodup.of_map _

/-- Every row passes `TableRow.checkSemigroup`. -/
theorem rows_checkSemigroup : ∀ r ∈ rows, r.checkSemigroup = true := by
  have h : rows.all TableRow.checkSemigroup = true := by
    simp only [rows, List.all_append, Semigroups1.rows_check, Semigroups2.rows_check,
        Semigroups3.rows_check, Semigroups4.rows_check, Bool.and_self]
  simpa only [List.all_eq_true] using h

/-- Every row is associative, the table of a semigroup. -/
theorem rows_checkAssociative : ∀ r ∈ rows, r.checkAssociative = true := fun r h => by
  have h := rows_checkSemigroup r h
  simp only [TableRow.checkSemigroup, Bool.and_eq_true_iff] at h
  exact h.2

end Catalogue.Census.Semigroups
