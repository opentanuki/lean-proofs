import Catalogue.Census.Rings1
import Catalogue.Census.Rings2
import Catalogue.Census.Rings3
import Catalogue.Census.Rings4
import Catalogue.Census.Rings5
import Catalogue.Census.Rings6
import Catalogue.Census.Rings7
import Catalogue.Census.Rings8

/-! The rings of order at most 31: F000459. The census has 785 rows: the main list, in increasing order
of the invariant `RingRow.invariant`, in the parts `Rings1` to `Rings8`. Each row is a ring given by
the orders of the cyclic factors of its additive group and its structure constants
(`Census.RingRow`), with the census key in a comment. The invariant takes distinct values on the 785
rows of the main list, so they are pairwise non-isomorphic. The checks are that every row passes
`RingRow.check`, which makes it a ring of order the product of its factor orders. -/

namespace Catalogue.Census.Rings

open Catalogue.Census

/-- The main list of rows, in increasing order of the invariant. -/
def mainRows : List RingRow := Rings1.rows ++ Rings2.rows ++ Rings3.rows ++ Rings4.rows ++
    Rings5.rows ++ Rings6.rows ++ Rings7.rows ++ Rings8.rows

/-- All rows of the census. -/
def rows : List RingRow := mainRows

/-- The census has 785 rows. -/
theorem rows_length : rows.length = 785 := by
  simp only [rows, mainRows, List.length_append, Rings1.rows_length, Rings2.rows_length,
      Rings3.rows_length, Rings4.rows_length, Rings5.rows_length, Rings6.rows_length,
      Rings7.rows_length, Rings8.rows_length]

/-- The invariant takes pairwise distinct values on the main list. -/
theorem invariant_nodup : (mainRows.map RingRow.invariant).Nodup := by
  refine nodup_map_of_ascendingOn (b := 0) ?_
  simp only [mainRows, ascendingOn_append, lastOn_append, Rings1.rows_ascending, Rings1.rows_last,
      Rings2.rows_ascending, Rings2.rows_last, Rings3.rows_ascending, Rings3.rows_last,
      Rings4.rows_ascending, Rings4.rows_last, Rings5.rows_ascending, Rings5.rows_last,
      Rings6.rows_ascending, Rings6.rows_last, Rings7.rows_ascending, Rings7.rows_last,
      Rings8.rows_ascending, Bool.and_self]

/-- Every row passes `RingRow.check`. -/
theorem rows_check : ∀ r ∈ rows, RingRow.check r = true := by
  have h : rows.all RingRow.check = true := by
    simp only [rows, mainRows, List.all_append, Rings1.rows_check, Rings2.rows_check,
        Rings3.rows_check, Rings4.rows_check, Rings5.rows_check, Rings6.rows_check,
        Rings7.rows_check, Rings8.rows_check, Bool.and_self]
  simpa only [List.all_eq_true] using h

/-- Every row is a ring, not necessarily commutative or with an identity. -/
@[instance_reducible] def ring (r : RingRow) (h : r ∈ rows) : NonUnitalRing r.Carrier :=
  RingRow.nonUnitalRing (rows_check r h)

/-- The order of the ring of a row is the product of its factor orders. -/
theorem rows_card : ∀ r ∈ rows, Fintype.card r.Carrier = ∏ i : Fin r.k, r.m i := fun _ _ => RingRow.card_carrier

end Catalogue.Census.Rings
