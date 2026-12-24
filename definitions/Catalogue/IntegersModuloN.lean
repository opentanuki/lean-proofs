import Catalogue.Basic

/-! The integers modulo `n` and their multiplication: O000951 (Integers modulo n) and M003102
(Modular multiplication).

The ring is Mathlib's `ZMod n`, a free module of rank one over itself with the basis `1`. The
record asks for `n ≥ 2`; the definitions accept every `n`. -/

namespace Catalogue

open Module

/-- The ring `ℤ/n` of integers modulo `n`, the quotient of the integers by the ideal of multiples
of `n`. -/
abbrev IntegersModuloN (n : ℕ) : Type := ZMod n

/-- The basis `1` of `ℤ/n` over itself. -/
noncomputable def IntegersModuloN.basis (n : ℕ) : Basis (Fin 1) (ZMod n) (IntegersModuloN n) :=
  Basis.singleton (Fin 1) (ZMod n)

/-- Modular multiplication, the bilinear map `(a, b) ↦ ab mod n` of rank one over `ℤ/n`. -/
noncomputable def modularMultiplication (n : ℕ) :
    IntegersModuloN n →ₗ[ZMod n] IntegersModuloN n →ₗ[ZMod n] IntegersModuloN n :=
  LinearMap.mul (ZMod n) (IntegersModuloN n)

end Catalogue
