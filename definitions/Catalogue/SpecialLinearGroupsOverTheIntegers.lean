import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-! The special linear groups over the integers: O000883 (Special linear groups over the integers).
The group `SL_n(ℤ)` is Mathlib's `Matrix.SpecialLinearGroup (Fin n) ℤ` of the `n × n` integer
matrices of determinant `1`, the points over `ℤ` of the special linear group `SL_n`. -/

namespace Catalogue

/-- The special linear group `SL_n(ℤ)` of the `n × n` integer matrices of determinant `1`. -/
abbrev SpecialLinearGroupsOverTheIntegers (n : ℕ) : Type :=
  Matrix.SpecialLinearGroup (Fin n) ℤ

end Catalogue
