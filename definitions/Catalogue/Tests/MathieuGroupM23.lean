import Catalogue.MathieuGroupM23

/-! Checks of the definition of O000522 (Mathieu group M23) against values computed in Python from the ATLAS
  generators: the orders of `a`, `b`, and `ab`, and the images of all points under `ab`. -/

namespace Catalogue.Tests.MathieuGroupM23

open Catalogue.MathieuGroupM23

/-- The permutation `a` has order 2. -/
example : (a) ^ 2 = 1 ∧ (a) ^ 1 ≠ 1 := by decide +kernel

/-- The permutation `b` has order 4. -/
example : (b) ^ 4 = 1 ∧ (b) ^ 2 ≠ 1 := by decide +kernel

/-- The permutation `a * b` has order 23. -/
example : (a * b) ^ 23 = 1 ∧ (a * b) ^ 1 ≠ 1 := by decide +kernel

set_option maxRecDepth 10000 in
/-- The images of the points `0, 1, …` under `ab`, which applies `b` first. -/
example : ∀ i, (a * b) i = (![14, 9, 1, 4, 6, 20, 7, 22, 21, 8, 3, 0, 18, 17, 16, 10, 15, 5, 19, 13, 11, 12, 2] : Fin 23 → Fin 23) i := by
  decide +kernel

end Catalogue.Tests.MathieuGroupM23
