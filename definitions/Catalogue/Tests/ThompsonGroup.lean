import Catalogue.ThompsonGroup

/-! Checks of the definition of O000539 (Thompson group): entries of the decoded standard generators
against the entries of the ATLAS file, read independently in Python, including the first and
last rows and columns and an entry of each nonzero value. -/

namespace Catalogue.Tests.ThompsonGroup

open Catalogue.ThompsonGroup

set_option maxRecDepth 100000 in
/-- Entries of the standard generator `a`, as (row, column) = value. -/
example : a 0 0 = 0 ∧ a 0 1 = 0 ∧ a 1 0 = 0 ∧ a 0 247 = 0 ∧ a 247 0 = 1 ∧ a 247 247 = 0 ∧ a 124 82 = 0 ∧ a 0 2 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Entries of the standard generator `b`, as (row, column) = value. -/
example : b 0 0 = 0 ∧ b 0 1 = 0 ∧ b 1 0 = 0 ∧ b 0 247 = 0 ∧ b 247 0 = 1 ∧ b 247 247 = 1 ∧ b 124 82 = 0 ∧ b 0 4 = 1 := by
  decide +kernel

end Catalogue.Tests.ThompsonGroup
