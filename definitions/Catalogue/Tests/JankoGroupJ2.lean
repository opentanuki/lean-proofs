import Catalogue.JankoGroupJ2

/-! Checks of the definition of O000525 (Janko group J2) against values computed in Python from the ATLAS
  generators: the orders of `a`, `b`, and `ab`, and the images of all points under `ab`. -/

namespace Catalogue.Tests.JankoGroupJ2

open Catalogue.JankoGroupJ2

/-- The permutation `a` has order 2. -/
example : (a) ^ 2 = 1 ∧ (a) ^ 1 ≠ 1 := by decide +kernel

/-- The permutation `b` has order 3. -/
example : (b) ^ 3 = 1 ∧ (b) ^ 1 ≠ 1 := by decide +kernel

/-- The permutation `a * b` has order 7. -/
example : (a * b) ^ 7 = 1 ∧ (a * b) ^ 1 ≠ 1 := by decide +kernel

set_option maxRecDepth 10000 in
/-- The images of the points `0, 1, …` under `ab`, which applies `b` first. -/
example : ∀ i, (a * b) i = (![78, 34, 35, 91, 95, 13, 54, 63, 77, 82, 19, 69, 26, 38, 76, 41, 60, 81, 48, 29, 50, 83, 10, 66, 93, 49, 62, 23, 86, 32, 99, 75, 18, 44, 25, 52, 56, 94, 68, 90, 7, 31, 42, 72, 96, 21, 39, 15, 22, 87, 43, 36, 70, 58, 89, 73, 8, 1, 14, 40, 71, 88, 53, 16, 37, 65, 33, 17, 85, 45, 6, 59, 67, 51, 64, 28, 12, 55, 11, 84, 24, 20, 79, 0, 46, 4, 47, 92, 80, 2, 9, 97, 57, 30, 3, 5, 98, 74, 27, 61] : Fin 100 → Fin 100) i := by
  decide +kernel

end Catalogue.Tests.JankoGroupJ2
