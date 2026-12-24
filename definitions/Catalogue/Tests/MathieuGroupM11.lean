import Catalogue.MathieuGroupM11

/-! Checks of the definition of O000519 (Mathieu group M11) against values computed in Python from the ATLAS
  generators: the orders of `a`, `b`, and `ab`, and the images of all points under `ab`. -/

namespace Catalogue.Tests.MathieuGroupM11

open Catalogue.MathieuGroupM11

/-- The permutation `a` has order 2. -/
example : (a) ^ 2 = 1 ∧ (a) ^ 1 ≠ 1 := by decide +kernel

/-- The permutation `b` has order 4. -/
example : (b) ^ 4 = 1 ∧ (b) ^ 2 ≠ 1 := by decide +kernel

/-- The permutation `a * b` has order 11. -/
example : (a * b) ^ 11 = 1 ∧ (a * b) ^ 1 ≠ 1 := by decide +kernel

set_option maxRecDepth 10000 in
/-- The images of the points `0, 1, …` under `ab`, which applies `b` first. -/
example : ∀ i, (a * b) i = (![10, 6, 8, 2, 5, 7, 4, 0, 9, 1, 3] : Fin 11 → Fin 11) i := by
  decide +kernel

end Catalogue.Tests.MathieuGroupM11
