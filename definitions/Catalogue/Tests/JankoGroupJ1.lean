import Catalogue.JankoGroupJ1

/-! Checks of the definition of O000524 (Janko group J1) against values computed in Python from the ATLAS
  generators: the orders of `a`, `b`, and `ab`, and the images of all points under `ab`. -/

namespace Catalogue.Tests.JankoGroupJ1

open Catalogue.JankoGroupJ1

/-- The permutation `a` has order 2. -/
example : (a) ^ 2 = 1 ∧ (a) ^ 1 ≠ 1 := by decide +kernel

/-- The permutation `b` has order 3. -/
example : (b) ^ 3 = 1 ∧ (b) ^ 1 ≠ 1 := by decide +kernel

/-- The permutation `a * b` has order 7. -/
example : (a * b) ^ 7 = 1 ∧ (a * b) ^ 1 ≠ 1 := by decide +kernel

set_option maxRecDepth 10000 in
/-- The images of the points `0, 1, …` under `ab`, which applies `b` first. -/
example : ∀ i, (a * b) i = (![122, 254, 20, 81, 82, 1, 121, 177, 42, 152, 49, 208, 136, 181, 127, 244, 31, 202, 57, 253, 261, 186, 93, 251, 221, 174, 92, 21, 135, 32, 70, 43, 225, 104, 209, 29, 157, 8, 68, 77, 10, 231, 71, 201, 14, 198, 215, 185, 27, 240, 172, 130, 196, 197, 151, 97, 78, 63, 96, 193, 125, 17, 138, 19, 158, 246, 59, 83, 9, 28, 133, 126, 117, 205, 87, 132, 169, 102, 23, 211, 116, 106, 170, 238, 189, 115, 55, 6, 180, 76, 36, 4, 124, 86, 183, 54, 134, 139, 163, 206, 234, 107, 154, 33, 223, 176, 69, 228, 145, 194, 35, 15, 218, 242, 85, 46, 64, 84, 187, 40, 149, 111, 80, 144, 250, 241, 245, 252, 114, 233, 249, 155, 258, 98, 50, 153, 51, 166, 236, 164, 52, 162, 12, 148, 160, 2, 91, 156, 204, 48, 119, 210, 109, 3, 5, 108, 110, 226, 222, 118, 140, 262, 61, 94, 22, 212, 100, 88, 90, 199, 257, 89, 178, 41, 182, 16, 72, 79, 217, 67, 200, 195, 101, 30, 265, 247, 216, 179, 112, 255, 235, 123, 165, 213, 264, 237, 191, 203, 219, 263, 227, 129, 24, 137, 66, 161, 34, 146, 45, 113, 75, 47, 56, 143, 142, 230, 120, 58, 73, 184, 168, 141, 0, 62, 18, 147, 260, 65, 256, 37, 128, 26, 99, 175, 53, 239, 103, 60, 159, 44, 243, 13, 232, 150, 74, 229, 167, 7, 171, 214, 173, 192, 190, 259, 39, 105, 25, 207, 95, 224, 220, 131, 188, 248, 38, 11] : Fin 266 → Fin 266) i := by
  decide +kernel

end Catalogue.Tests.JankoGroupJ1
