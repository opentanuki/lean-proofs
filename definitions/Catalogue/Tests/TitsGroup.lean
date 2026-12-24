import Catalogue.TitsGroup

/-! Checks of the definition of O000518 (Tits group): entries of the decoded standard generators
against the entries of the ATLAS file, read independently in Python, including the first and
last rows and columns and an entry of each nonzero value. -/

namespace Catalogue.Tests.TitsGroup

open Catalogue.TitsGroup

set_option maxRecDepth 100000 in
/-- Entries of the standard generator `a`, as (row, column) = value. -/
example : a 0 0 = 0 ∧ a 0 1 = 0 ∧ a 1 0 = 0 ∧ a 0 25 = 0 ∧ a 25 0 = 0 ∧ a 25 25 = 1 ∧ a 13 8 = 0 ∧ a 0 2 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Entries of the standard generator `b`, as (row, column) = value. -/
example : b 0 0 = 0 ∧ b 0 1 = 0 ∧ b 1 0 = 1 ∧ b 0 25 = 0 ∧ b 25 0 = 0 ∧ b 25 25 = 1 ∧ b 13 8 = 0 ∧ b 0 3 = 1 := by
  decide +kernel

end Catalogue.Tests.TitsGroup
