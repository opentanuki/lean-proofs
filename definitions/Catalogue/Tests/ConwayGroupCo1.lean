import Catalogue.ConwayGroupCo1

/-! Checks of the definition of O000536 (Conway group Co1): entries of the decoded standard generators
against the entries of the ATLAS file, read independently in Python, including the first and
last rows and columns and an entry of each nonzero value. -/

namespace Catalogue.Tests.ConwayGroupCo1

open Catalogue.ConwayGroupCo1

set_option maxRecDepth 100000 in
/-- Entries of the standard generator `a`, as (row, column) = value. -/
example : a 0 0 = 0 ∧ a 0 1 = 1 ∧ a 1 0 = 0 ∧ a 0 23 = 1 ∧ a 23 0 = 0 ∧ a 23 23 = 1 ∧ a 12 8 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Entries of the standard generator `b`, as (row, column) = value. -/
example : b 0 0 = 1 ∧ b 0 1 = 1 ∧ b 1 0 = 1 ∧ b 0 23 = 0 ∧ b 23 0 = 1 ∧ b 23 23 = 1 ∧ b 12 8 = 0 := by
  decide +kernel

end Catalogue.Tests.ConwayGroupCo1
