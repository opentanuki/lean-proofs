import Catalogue.LyonsGroup

/-! Checks of the definition of O000538 (Lyons group): entries of the decoded standard generators
against the entries of the ATLAS file, read independently in Python, including the first and
last rows and columns and an entry of each nonzero value. -/

namespace Catalogue.Tests.LyonsGroup

open Catalogue.LyonsGroup

set_option maxRecDepth 100000 in
/-- Entries of the standard generator `a`, as (row, column) = value. -/
example : a 0 0 = 2 ∧ a 0 1 = 0 ∧ a 1 0 = 0 ∧ a 0 110 = 0 ∧ a 110 0 = 0 ∧ a 110 110 = 4 ∧ a 55 37 = 0 ∧ a 45 45 = 1 ∧ a 55 55 = 3 ∧ a 100 100 = 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Entries of the standard generator `b`, as (row, column) = value. -/
example : b 0 0 = 4 ∧ b 0 1 = 3 ∧ b 1 0 = 1 ∧ b 0 110 = 1 ∧ b 110 0 = 2 ∧ b 110 110 = 0 ∧ b 55 37 = 3 ∧ b 0 8 = 1 ∧ b 0 2 = 2 := by
  decide +kernel

end Catalogue.Tests.LyonsGroup
