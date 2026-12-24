import Catalogue.FischerGroupFi23

/-! Checks of the definition of O000541 (Fischer group Fi23): entries of the decoded standard generators
against the entries of the ATLAS file, read independently in Python, including the first and
last rows and columns and an entry of each nonzero value. -/

namespace Catalogue.Tests.FischerGroupFi23

open Catalogue.FischerGroupFi23

set_option maxRecDepth 100000 in
/-- Entries of the standard generator `a`, as (row, column) = value. -/
example : a 0 0 = 1 ∧ a 0 1 = 1 ∧ a 1 0 = 1 ∧ a 0 781 = 1 ∧ a 781 0 = 1 ∧ a 781 781 = 0 ∧ a 391 260 = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Entries of the standard generator `b`, as (row, column) = value. -/
example : b 0 0 = 0 ∧ b 0 1 = 1 ∧ b 1 0 = 0 ∧ b 0 781 = 0 ∧ b 781 0 = 1 ∧ b 781 781 = 1 ∧ b 391 260 = 0 := by
  decide +kernel

end Catalogue.Tests.FischerGroupFi23
