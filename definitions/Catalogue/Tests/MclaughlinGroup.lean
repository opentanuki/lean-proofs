import Catalogue.MclaughlinGroup

/-! Checks of the definition of O000529 (McLaughlin group) against values computed in Python from the ATLAS
  generators: the orders of `a`, `b`, and `ab`, and the images of all points under `ab`. -/

namespace Catalogue.Tests.MclaughlinGroup

open Catalogue.MclaughlinGroup

/-- The permutation `a` has order 2. -/
example : (a) ^ 2 = 1 ∧ (a) ^ 1 ≠ 1 := by decide +kernel

/-- The permutation `b` has order 5. -/
example : (b) ^ 5 = 1 ∧ (b) ^ 1 ≠ 1 := by decide +kernel

/-- The permutation `a * b` has order 11. -/
example : (a * b) ^ 11 = 1 ∧ (a * b) ^ 1 ≠ 1 := by decide +kernel

set_option maxRecDepth 10000 in
/-- The images of the points `0, 1, …` under `ab`, which applies `b` first. -/
example : ∀ i, (a * b) i = (![81, 252, 104, 221, 237, 226, 159, 250, 182, 222, 201, 12, 143, 6, 19, 125, 111, 194, 270, 127, 32, 115, 30, 24, 155, 20, 137, 8, 209, 26, 207, 225, 262, 170, 233, 253, 235, 217, 169, 9, 91, 247, 138, 258, 88, 120, 90, 4, 195, 251, 184, 15, 122, 45, 261, 166, 105, 56, 212, 255, 11, 180, 148, 161, 240, 10, 234, 25, 134, 204, 176, 33, 241, 205, 260, 139, 16, 181, 257, 185, 118, 144, 196, 177, 0, 163, 200, 51, 23, 273, 164, 227, 269, 96, 46, 272, 189, 174, 145, 80, 110, 28, 39, 124, 17, 264, 112, 83, 172, 7, 259, 75, 219, 198, 52, 157, 66, 107, 49, 70, 76, 64, 128, 21, 62, 35, 42, 158, 102, 43, 121, 183, 214, 153, 136, 239, 267, 213, 152, 78, 171, 178, 220, 95, 271, 58, 41, 256, 223, 57, 242, 37, 69, 202, 190, 97, 146, 187, 231, 150, 274, 197, 232, 133, 236, 29, 249, 268, 175, 1, 106, 192, 55, 61, 199, 216, 38, 229, 243, 117, 151, 126, 188, 18, 266, 71, 208, 254, 135, 98, 203, 92, 65, 53, 206, 132, 36, 245, 50, 100, 5, 129, 210, 34, 40, 31, 123, 114, 101, 3, 54, 215, 142, 68, 160, 165, 238, 14, 73, 141, 72, 82, 22, 246, 103, 87, 263, 77, 154, 84, 108, 173, 86, 167, 47, 186, 27, 99, 119, 94, 89, 93, 60, 79, 59, 224, 63, 248, 109, 149, 244, 116, 168, 218, 2, 156, 265, 193, 74, 44, 140, 147, 130, 131, 230, 85, 48, 211, 191, 228, 162, 179, 13, 67, 113] : Fin 275 → Fin 275) i := by
  decide +kernel

end Catalogue.Tests.MclaughlinGroup
