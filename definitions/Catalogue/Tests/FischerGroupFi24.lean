import Catalogue.FischerGroupFi24

/-! Checks of the definition of O000542 (Fischer group Fi24'): entries of the decoded standard generators
against the entries of the ATLAS file, read independently in Python, including the first and
last rows and columns and an entry of each nonzero value. -/

namespace Catalogue.Tests.FischerGroupFi24

open Catalogue.FischerGroupFi24

set_option maxRecDepth 100000 in
/-- Entries of the standard generator `a`, as (row, column) = value. -/
example : a 0 0 = 2 ∧ a 0 1 = 0 ∧ a 1 0 = 0 ∧ a 0 780 = 2 ∧ a 780 0 = 1 ∧ a 780 780 = 1 ∧ a 390 260 = 2 ∧ a 0 2 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Entries of the standard generator `b`, as (row, column) = value. -/
example : b 0 0 = 2 ∧ b 0 1 = 1 ∧ b 1 0 = 1 ∧ b 0 780 = 0 ∧ b 780 0 = 1 ∧ b 780 780 = 0 ∧ b 390 260 = 0 := by
  decide +kernel

end Catalogue.Tests.FischerGroupFi24
