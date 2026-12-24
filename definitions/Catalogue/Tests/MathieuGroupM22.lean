import Catalogue.MathieuGroupM22

/-! Checks of the definition of O000521 (Mathieu group M22) against values computed in Python from the ATLAS
  generators: the orders of `a`, `b`, and `ab`, and the images of all points under `ab`. -/

namespace Catalogue.Tests.MathieuGroupM22

open Catalogue.MathieuGroupM22

/-- The permutation `a` has order 2. -/
example : (a) ^ 2 = 1 ∧ (a) ^ 1 ≠ 1 := by decide +kernel

/-- The permutation `b` has order 4. -/
example : (b) ^ 4 = 1 ∧ (b) ^ 2 ≠ 1 := by decide +kernel

/-- The permutation `a * b` has order 11. -/
example : (a * b) ^ 11 = 1 ∧ (a * b) ^ 1 ≠ 1 := by decide +kernel

set_option maxRecDepth 10000 in
/-- The images of the points `0, 1, …` under `ab`, which applies `b` first. -/
example : ∀ i, (a * b) i = (![5, 17, 20, 0, 3, 13, 14, 10, 9, 1, 16, 4, 7, 19, 21, 2, 18, 11, 6, 8, 12, 15] : Fin 22 → Fin 22) i := by
  decide +kernel

end Catalogue.Tests.MathieuGroupM22
