import Catalogue.Quaternions

/-! The Lipschitz quaternions: O000966 (Lipschitz quaternions).

The ring of quaternions with integer coordinates is the algebra of quaternions over the integers,
`Catalogue.Quaternions ℤ`, Mathlib's `ℍ[ℤ]`, with basis `1, i, j, k`. Its multiplication, squaring,
conjugation, addition, and norm are those of the quaternions over `ℤ`. -/

namespace Catalogue

open Module

/-- The Lipschitz quaternions `a + bi + cj + dk` with integer coordinates, the quaternions over `ℤ`. -/
abbrev LipschitzQuaternions : Type :=
  Quaternions ℤ

/-- The basis `1, i, j, k` of the Lipschitz quaternions. -/
noncomputable def LipschitzQuaternions.basis : Basis (Fin 4) ℤ LipschitzQuaternions :=
  Quaternions.basis ℤ

end Catalogue
