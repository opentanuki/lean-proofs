import Catalogue.JankoGroupJ4

/-! Checks of the definition of O000527 (Janko group J4): entries of the decoded standard generators
against the entries of the ATLAS file, read independently in Python, including the first and
last rows and columns and an entry of each nonzero value. -/

namespace Catalogue.Tests.JankoGroupJ4

open Catalogue.JankoGroupJ4

set_option maxRecDepth 100000 in
/-- Entries of the standard generator `a`, as (row, column) = value. -/
example : a 0 0 = 0 ∧ a 0 1 = 1 ∧ a 1 0 = 0 ∧ a 0 111 = 0 ∧ a 111 0 = 1 ∧ a 111 111 = 1 ∧ a 56 37 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Entries of the standard generator `b`, as (row, column) = value. -/
example : b 0 0 = 1 ∧ b 0 1 = 0 ∧ b 1 0 = 1 ∧ b 0 111 = 0 ∧ b 111 0 = 0 ∧ b 111 111 = 0 ∧ b 56 37 = 1 := by
  decide +kernel

end Catalogue.Tests.JankoGroupJ4
