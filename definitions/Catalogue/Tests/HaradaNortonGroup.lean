import Catalogue.HaradaNortonGroup

/-! Checks of the definition of O000537 (Harada-Norton group): entries of the decoded standard generators
against the entries of the ATLAS file, read independently in Python, including the first and
last rows and columns and an entry of each nonzero value. -/

namespace Catalogue.Tests.HaradaNortonGroup

open Catalogue.HaradaNortonGroup

set_option maxRecDepth 100000 in
/-- Entries of the standard generator `a`, as (row, column) = value. -/
example : a 0 0 = 1 ∧ a 0 1 = 0 ∧ a 1 0 = 0 ∧ a 0 132 = 0 ∧ a 132 0 = 0 ∧ a 132 132 = 1 ∧ a 66 44 = 0 ∧ a 110 4 = 2 ∧ a 110 6 = 3 ∧ a 110 9 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Entries of the standard generator `b`, as (row, column) = value. -/
example : b 0 0 = 0 ∧ b 0 1 = 1 ∧ b 1 0 = 0 ∧ b 0 132 = 0 ∧ b 132 0 = 0 ∧ b 132 132 = 0 ∧ b 66 44 = 0 ∧ b 108 0 = 2 ∧ b 108 3 = 3 ∧ b 108 2 = 4 := by
  decide +kernel

end Catalogue.Tests.HaradaNortonGroup
