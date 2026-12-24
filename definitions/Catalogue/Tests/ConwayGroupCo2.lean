import Catalogue.ConwayGroupCo2

/-! Checks of the definition of O000535 (Conway group Co2): entries of the decoded standard generators
against the entries of the ATLAS file, read independently in Python, including the first and
last rows and columns and an entry of each nonzero value. -/

namespace Catalogue.Tests.ConwayGroupCo2

open Catalogue.ConwayGroupCo2

set_option maxRecDepth 100000 in
/-- Entries of the standard generator `a`, as (row, column) = value. -/
example : a 0 0 = 0 ∧ a 0 1 = 1 ∧ a 1 0 = 1 ∧ a 0 21 = 0 ∧ a 21 0 = 1 ∧ a 21 21 = 1 ∧ a 11 7 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Entries of the standard generator `b`, as (row, column) = value. -/
example : b 0 0 = 0 ∧ b 0 1 = 0 ∧ b 1 0 = 0 ∧ b 0 21 = 0 ∧ b 21 0 = 1 ∧ b 21 21 = 0 ∧ b 11 7 = 0 ∧ b 0 2 = 1 := by
  decide +kernel

end Catalogue.Tests.ConwayGroupCo2
