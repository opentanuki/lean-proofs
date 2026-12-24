import Catalogue.OnanGroup

/-! Checks of the definition of O000533 (O'Nan group): entries of the decoded standard generators
against the entries of the ATLAS file, read independently in Python, including the first and
last rows and columns and an entry of each nonzero value. -/

namespace Catalogue.Tests.OnanGroup

open Catalogue.OnanGroup

set_option maxRecDepth 100000 in
/-- Entries of the standard generator `a`, as (row, column) = value. -/
example : a 0 0 = 0 ∧ a 0 1 = 1 ∧ a 1 0 = 1 ∧ a 0 153 = 0 ∧ a 153 0 = 1 ∧ a 153 153 = 1 ∧ a 77 51 = 0 ∧ a 99 0 = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Entries of the standard generator `b`, as (row, column) = value. -/
example : b 0 0 = 0 ∧ b 0 1 = 0 ∧ b 1 0 = 0 ∧ b 0 153 = 0 ∧ b 153 0 = 0 ∧ b 153 153 = 0 ∧ b 77 51 = 0 ∧ b 0 2 = 1 ∧ b 1 1 = 2 := by
  decide +kernel

end Catalogue.Tests.OnanGroup
