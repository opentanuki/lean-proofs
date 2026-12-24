import Catalogue.MathieuGroupM24

/-! Checks of the definition of O000523 (Mathieu group M24) against values computed in Python from the ATLAS
  generators: the orders of `a`, `b`, and `ab`, and the images of all points under `ab`. -/

namespace Catalogue.Tests.MathieuGroupM24

open Catalogue.MathieuGroupM24

/-- The permutation `a` has order 2. -/
example : (a) ^ 2 = 1 ∧ (a) ^ 1 ≠ 1 := by decide +kernel

/-- The permutation `b` has order 3. -/
example : (b) ^ 3 = 1 ∧ (b) ^ 1 ≠ 1 := by decide +kernel

/-- The permutation `a * b` has order 23. -/
example : (a * b) ^ 23 = 1 ∧ (a * b) ^ 1 ≠ 1 := by decide +kernel

set_option maxRecDepth 10000 in
/-- The images of the points `0, 1, …` under `ab`, which applies `b` first. -/
example : ∀ i, (a * b) i = (![0, 11, 5, 8, 10, 3, 1, 14, 7, 12, 17, 20, 2, 6, 16, 4, 13, 18, 19, 23, 15, 22, 9, 21] : Fin 24 → Fin 24) i := by
  decide +kernel

end Catalogue.Tests.MathieuGroupM24
