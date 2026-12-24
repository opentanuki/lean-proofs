import Catalogue.SuzukiSporadicGroup

/-! Checks of the definition of O000532 (Suzuki sporadic group): entries of the decoded standard generators
against the entries of the ATLAS file, read independently in Python, including the first and
last rows and columns and an entry of each nonzero value. -/

namespace Catalogue.Tests.SuzukiSporadicGroup

open Catalogue.SuzukiSporadicGroup

set_option maxRecDepth 100000 in
/-- Entries of the standard generator `a`, as (row, column) = value. -/
example : a 0 0 = 2 ∧ a 0 1 = 0 ∧ a 1 0 = 1 ∧ a 0 63 = 2 ∧ a 63 0 = 1 ∧ a 63 63 = 0 ∧ a 32 21 = 0 ∧ a 0 4 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Entries of the standard generator `b`, as (row, column) = value. -/
example : b 0 0 = 1 ∧ b 0 1 = 0 ∧ b 1 0 = 0 ∧ b 0 63 = 0 ∧ b 63 0 = 1 ∧ b 63 63 = 2 ∧ b 32 21 = 0 ∧ b 2 0 = 2 := by
  decide +kernel

end Catalogue.Tests.SuzukiSporadicGroup
