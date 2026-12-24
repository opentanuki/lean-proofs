import Catalogue.FischerGroupFi22

/-! Checks of the definition of O000540 (Fischer group Fi22): entries of the decoded standard generators
against the entries of the ATLAS file, read independently in Python, including the first and
last rows and columns and an entry of each nonzero value. -/

namespace Catalogue.Tests.FischerGroupFi22

open Catalogue.FischerGroupFi22

set_option maxRecDepth 100000 in
/-- Entries of the standard generator `a`, as (row, column) = value. -/
example : a 0 0 = 0 ∧ a 0 1 = 1 ∧ a 1 0 = 1 ∧ a 0 77 = 0 ∧ a 77 0 = 1 ∧ a 77 77 = 1 ∧ a 39 26 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Entries of the standard generator `b`, as (row, column) = value. -/
example : b 0 0 = 0 ∧ b 0 1 = 0 ∧ b 1 0 = 0 ∧ b 0 77 = 0 ∧ b 77 0 = 0 ∧ b 77 77 = 1 ∧ b 39 26 = 0 ∧ b 0 2 = 1 := by
  decide +kernel

end Catalogue.Tests.FischerGroupFi22
