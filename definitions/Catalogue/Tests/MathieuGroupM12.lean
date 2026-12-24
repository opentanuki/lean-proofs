import Catalogue.MathieuGroupM12

/-! Checks of the definition of O000520 (Mathieu group M12) against values computed in Python from the ATLAS
  generators: the orders of `a`, `b`, and `ab`, and the images of all points under `ab`. -/

namespace Catalogue.Tests.MathieuGroupM12

open Catalogue.MathieuGroupM12

/-- The permutation `a` has order 2. -/
example : (a) ^ 2 = 1 ∧ (a) ^ 1 ≠ 1 := by decide +kernel

/-- The permutation `b` has order 3. -/
example : (b) ^ 3 = 1 ∧ (b) ^ 1 ≠ 1 := by decide +kernel

/-- The permutation `a * b` has order 11. -/
example : (a * b) ^ 11 = 1 ∧ (a * b) ^ 1 ≠ 1 := by decide +kernel

set_option maxRecDepth 10000 in
/-- The images of the points `0, 1, …` under `ab`, which applies `b` first. -/
example : ∀ i, (a * b) i = (![7, 9, 0, 1, 5, 2, 11, 8, 3, 6, 10, 4] : Fin 12 → Fin 12) i := by
  decide +kernel

end Catalogue.Tests.MathieuGroupM12
