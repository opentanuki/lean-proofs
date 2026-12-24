import Catalogue.JankoGroupJ3

/-! Checks of the definition of O000526 (Janko group J3): entries of the decoded standard generators
against the entries of the ATLAS file, read independently in Python, including the first and
last rows and columns and an entry of each nonzero value. -/

namespace Catalogue.Tests.JankoGroupJ3

open Catalogue.JankoGroupJ3

set_option maxRecDepth 100000 in
/-- Entries of the standard generator `a`, as (row, column) = value. -/
example : a 0 0 = 0 ∧ a 0 1 = 1 ∧ a 1 0 = 1 ∧ a 0 79 = 0 ∧ a 79 0 = 1 ∧ a 79 79 = 0 ∧ a 40 26 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Entries of the standard generator `b`, as (row, column) = value. -/
example : b 0 0 = 0 ∧ b 0 1 = 0 ∧ b 1 0 = 0 ∧ b 0 79 = 0 ∧ b 79 0 = 0 ∧ b 79 79 = 0 ∧ b 40 26 = 0 ∧ b 0 2 = 1 := by
  decide +kernel

end Catalogue.Tests.JankoGroupJ3
