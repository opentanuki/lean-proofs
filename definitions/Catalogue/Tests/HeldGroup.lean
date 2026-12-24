import Catalogue.HeldGroup

/-! Checks of the definition of O000530 (Held group): entries of the decoded standard generators
against the entries of the ATLAS file, read independently in Python, including the first and
last rows and columns and an entry of each nonzero value. -/

namespace Catalogue.Tests.HeldGroup

open Catalogue.HeldGroup

set_option maxRecDepth 100000 in
/-- Entries of the standard generator `a`, as (row, column) = value. -/
example : a 0 0 = 0 ∧ a 0 1 = 1 ∧ a 1 0 = 1 ∧ a 0 50 = 0 ∧ a 50 0 = 0 ∧ a 50 50 = 1 ∧ a 25 17 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Entries of the standard generator `b`, as (row, column) = value. -/
example : b 0 0 = 0 ∧ b 0 1 = 0 ∧ b 1 0 = 0 ∧ b 0 50 = 0 ∧ b 50 0 = 1 ∧ b 50 50 = 1 ∧ b 25 17 = 0 ∧ b 0 2 = 1 := by
  decide +kernel

end Catalogue.Tests.HeldGroup
