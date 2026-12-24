import Catalogue.HigmanSimsGroup

/-! Checks of the definition of O000528 (Higman-Sims group) against values computed in Python from the ATLAS
  generators: the orders of `a`, `b`, and `ab`, and the images of all points under `ab`. -/

namespace Catalogue.Tests.HigmanSimsGroup

open Catalogue.HigmanSimsGroup

/-- The permutation `a` has order 2. -/
example : (a) ^ 2 = 1 ∧ (a) ^ 1 ≠ 1 := by decide +kernel

/-- The permutation `b` has order 5. -/
example : (b) ^ 5 = 1 ∧ (b) ^ 1 ≠ 1 := by decide +kernel

/-- The permutation `a * b` has order 11. -/
example : (a * b) ^ 11 = 1 ∧ (a * b) ^ 1 ≠ 1 := by decide +kernel

set_option maxRecDepth 10000 in
/-- The images of the points `0, 1, …` under `ab`, which applies `b` first. -/
example : ∀ i, (a * b) i = (![48, 98, 39, 88, 84, 26, 24, 37, 46, 22, 14, 70, 9, 2, 83, 19, 80, 68, 47, 12, 21, 63, 28, 86, 16, 57, 65, 33, 76, 7, 34, 4, 18, 72, 92, 67, 41, 71, 93, 58, 79, 11, 42, 60, 89, 90, 59, 82, 36, 6, 61, 99, 38, 78, 81, 66, 8, 95, 64, 49, 62, 5, 13, 29, 10, 23, 40, 45, 87, 85, 52, 35, 53, 1, 75, 56, 77, 73, 55, 69, 74, 0, 96, 43, 91, 27, 25, 3, 94, 30, 20, 44, 51, 54, 32, 97, 17, 50, 15, 31] : Fin 100 → Fin 100) i := by
  decide +kernel

end Catalogue.Tests.HigmanSimsGroup
