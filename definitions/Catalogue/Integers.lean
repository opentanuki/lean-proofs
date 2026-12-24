import Catalogue.Basic

/-! The integers and their multiplication: O000950 (Integers) and M003101 (Integer
multiplication).

The ring is Mathlib's `ℤ`, a free module of rank one over itself with the basis `1`, so that the
coordinate of an integer is the integer itself. -/

namespace Catalogue

open Module

/-- The integers `ℤ`, the commutative ring with identity that admits exactly one homomorphism of
unital rings into every unital ring. -/
abbrev Integers : Type := ℤ

/-- The basis `1` of the integers over themselves. -/
noncomputable def Integers.basis : Basis (Fin 1) ℤ Integers :=
  Basis.singleton (Fin 1) ℤ

/-- Integer multiplication, the bilinear map `(a, b) ↦ ab` of rank one over the integers. -/
noncomputable def integerMultiplication : Integers →ₗ[ℤ] Integers →ₗ[ℤ] Integers :=
  LinearMap.mul ℤ Integers

end Catalogue
