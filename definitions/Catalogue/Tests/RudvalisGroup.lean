import Catalogue.RudvalisGroup

/-! Checks of the definition of O000531 (Rudvalis group): entries of the decoded standard generators
against the entries of the ATLAS file, read independently in Python, including the first and
last rows and columns and an entry of each nonzero value. -/

namespace Catalogue.Tests.RudvalisGroup

open Catalogue.RudvalisGroup

set_option maxRecDepth 100000 in
/-- Entries of the standard generator `a`, as (row, column) = value. -/
example : a 0 0 = 1 ∧ a 0 1 = 1 ∧ a 1 0 = 0 ∧ a 0 27 = 0 ∧ a 27 0 = 0 ∧ a 27 27 = 0 ∧ a 14 9 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Entries of the standard generator `b`, as (row, column) = value. -/
example : b 0 0 = 1 ∧ b 0 1 = 1 ∧ b 1 0 = 0 ∧ b 0 27 = 1 ∧ b 27 0 = 0 ∧ b 27 27 = 0 ∧ b 14 9 = 0 := by
  decide +kernel

end Catalogue.Tests.RudvalisGroup
