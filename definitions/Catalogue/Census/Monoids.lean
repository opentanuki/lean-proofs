import Catalogue.Census.Monoids1
import Catalogue.Census.Monoids2
import Catalogue.Census.Monoids3
import Catalogue.Census.Monoids4
import Catalogue.Census.Monoids5
import Catalogue.Census.Monoids6

/-! The monoids of order at most six: F000454. The 1565 rows are the monoids of orders 1 to 6 up to
isomorphism and anti-isomorphism, each by the table of `SmallSemigroup(n, i)` of Smallsemi, the GAP
library of small semigroups by Distler and Mitchell, with its elements numbered from `0`. Each table
is stored in the bytes of one number `W` (`Census.TableRow`), the entry in row `i` and column `j` of
a table of order `n` being byte `n i + j` counted from the least significant byte. The rows are
listed in increasing order of `invariant true`, an invariant under isomorphism and anti-isomorphism,
with the Smallsemi identifier of each row in a comment. The invariant takes distinct values on the
rows, so the rows are pairwise neither isomorphic nor anti-isomorphic. The parts `Monoids1` to
`Monoids6` check that every stored byte is an entry of its table and every table is associative with
a two-sided identity, the table of a monoid. -/

namespace Catalogue.Census.Monoids

open Catalogue.Census

/-- The tables of the monoids of order at most six, in increasing order of the invariant. -/
def rows : List TableRow := Monoids1.rows ++ Monoids2.rows ++ Monoids3.rows ++ Monoids4.rows ++
    Monoids5.rows ++ Monoids6.rows

/-- The census has 1565 rows. -/
theorem rows_length : rows.length = 1565 := by
  simp only [rows, List.length_append, Monoids1.rows_length, Monoids2.rows_length,
      Monoids3.rows_length, Monoids4.rows_length, Monoids5.rows_length, Monoids6.rows_length]

/-- The invariant under isomorphism and anti-isomorphism takes pairwise distinct values on the rows. -/
theorem invariant_nodup : (rows.map (invariant true)).Nodup := by
  refine nodup_map_of_ascendingBy (b := 0) ?_
  simp only [rows, ascendingBy_append, lastBy_append, Monoids1.rows_ascending, Monoids1.rows_last,
      Monoids2.rows_ascending, Monoids2.rows_last, Monoids3.rows_ascending, Monoids3.rows_last,
      Monoids4.rows_ascending, Monoids4.rows_last, Monoids5.rows_ascending, Monoids5.rows_last,
      Monoids6.rows_ascending, Bool.and_self]

/-- The rows are pairwise distinct. -/
theorem rows_nodup : rows.Nodup := invariant_nodup.of_map _

/-- Every row passes `TableRow.checkMonoid`. -/
theorem rows_checkMonoid : ∀ r ∈ rows, r.checkMonoid = true := by
  have h : rows.all TableRow.checkMonoid = true := by
    simp only [rows, List.all_append, Monoids1.rows_check, Monoids2.rows_check, Monoids3.rows_check,
        Monoids4.rows_check, Monoids5.rows_check, Monoids6.rows_check, Bool.and_self]
  simpa only [List.all_eq_true] using h

/-- Every row is associative, the table of a semigroup. -/
theorem rows_checkAssociative : ∀ r ∈ rows, r.checkAssociative = true := fun r h => by
  have h := rows_checkMonoid r h
  simp only [TableRow.checkMonoid, TableRow.checkSemigroup, Bool.and_eq_true_iff] at h
  exact h.1.2

/-- Every row has a two-sided identity, so that it is the table of a monoid. -/
theorem rows_isUnital : ∀ r ∈ rows, Catalogue.Properties.IsUnital r.table.Carrier :=
    fun r h => by
  have h := rows_checkMonoid r h
  simp only [TableRow.checkMonoid, Bool.and_eq_true_iff] at h
  exact r.isUnital h.2

end Catalogue.Census.Monoids
