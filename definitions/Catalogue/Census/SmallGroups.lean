import Catalogue.Census.SmallGroups1
import Catalogue.Census.SmallGroups2
import Catalogue.Census.SmallGroups3
import Catalogue.Census.SmallGroups4
import Catalogue.Census.SmallGroups5
import Catalogue.Census.SmallGroups6
import Catalogue.Census.SmallGroups7
import Catalogue.Census.SmallGroups8
import Catalogue.Census.SmallGroups9
import Catalogue.Census.SmallGroups10
import Catalogue.Census.SmallGroups11
import Catalogue.Census.SmallGroups12
import Catalogue.Census.SmallGroups13
import Catalogue.Census.SmallGroups14
import Catalogue.Census.SmallGroups15
import Catalogue.Census.SmallGroups16
import Catalogue.Census.SmallGroups17
import Catalogue.Census.SmallGroups18
import Catalogue.Census.SmallGroups19
import Catalogue.Census.SmallGroups20
import Catalogue.Census.SmallGroups21
import Catalogue.Census.SmallGroups22
import Catalogue.Census.SmallGroups23
import Catalogue.Census.SmallGroups24
import Catalogue.Census.SmallGroups25
import Catalogue.Census.SmallGroups26
import Catalogue.Census.SmallGroups27

/-! Groups of order at most 32: F000440.

The 144 rows of the census of groups of order at most 32, the rows of its 27 parts in order, each of
which proves that its rows are tables of groups and lists their isomorphism invariants
`GroupRow.groupInvariant`. The invariants are pairwise different, so the rows hold pairwise
nonisomorphic groups. -/

namespace Catalogue.Census.SmallGroups

open Catalogue.CensusGroups

/-- The rows of the census, the rows of its parts in order. -/
def rows : List GroupRow :=
  SmallGroups1.rows ++
    SmallGroups2.rows ++
    SmallGroups3.rows ++
    SmallGroups4.rows ++
    SmallGroups5.rows ++
    SmallGroups6.rows ++
    SmallGroups7.rows ++
    SmallGroups8.rows ++
    SmallGroups9.rows ++
    SmallGroups10.rows ++
    SmallGroups11.rows ++
    SmallGroups12.rows ++
    SmallGroups13.rows ++
    SmallGroups14.rows ++
    SmallGroups15.rows ++
    SmallGroups16.rows ++
    SmallGroups17.rows ++
    SmallGroups18.rows ++
    SmallGroups19.rows ++
    SmallGroups20.rows ++
    SmallGroups21.rows ++
    SmallGroups22.rows ++
    SmallGroups23.rows ++
    SmallGroups24.rows ++
    SmallGroups25.rows ++
    SmallGroups26.rows ++
    SmallGroups27.rows

/-- The census has 144 rows. -/
theorem rows_length : rows.length = 144 := by
  simp only [rows, List.length_append, SmallGroups1.rows_length, SmallGroups2.rows_length, SmallGroups3.rows_length, SmallGroups4.rows_length, SmallGroups5.rows_length, SmallGroups6.rows_length, SmallGroups7.rows_length, SmallGroups8.rows_length, SmallGroups9.rows_length, SmallGroups10.rows_length, SmallGroups11.rows_length, SmallGroups12.rows_length, SmallGroups13.rows_length, SmallGroups14.rows_length, SmallGroups15.rows_length, SmallGroups16.rows_length, SmallGroups17.rows_length, SmallGroups18.rows_length, SmallGroups19.rows_length, SmallGroups20.rows_length, SmallGroups21.rows_length, SmallGroups22.rows_length, SmallGroups23.rows_length, SmallGroups24.rows_length, SmallGroups25.rows_length, SmallGroups26.rows_length, SmallGroups27.rows_length]

set_option maxHeartbeats 400000000 in
/-- The rows have pairwise different isomorphism invariants. -/
theorem rows_invariants_nodup : (rows.map GroupRow.groupInvariant).Nodup := by
  simp only [rows, List.map_append, SmallGroups1.rows_invariants, SmallGroups2.rows_invariants, SmallGroups3.rows_invariants, SmallGroups4.rows_invariants, SmallGroups5.rows_invariants, SmallGroups6.rows_invariants, SmallGroups7.rows_invariants, SmallGroups8.rows_invariants, SmallGroups9.rows_invariants, SmallGroups10.rows_invariants, SmallGroups11.rows_invariants, SmallGroups12.rows_invariants, SmallGroups13.rows_invariants, SmallGroups14.rows_invariants, SmallGroups15.rows_invariants, SmallGroups16.rows_invariants, SmallGroups17.rows_invariants, SmallGroups18.rows_invariants, SmallGroups19.rows_invariants, SmallGroups20.rows_invariants, SmallGroups21.rows_invariants, SmallGroups22.rows_invariants, SmallGroups23.rows_invariants, SmallGroups24.rows_invariants, SmallGroups25.rows_invariants, SmallGroups26.rows_invariants, SmallGroups27.rows_invariants]
  decide +kernel

end Catalogue.Census.SmallGroups
