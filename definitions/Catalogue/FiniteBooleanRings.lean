import Catalogue.Basic

/-! The finite Boolean rings: O000955 (Finite Boolean rings).

The Boolean ring of the subsets of `{1, …, n}` is the product `𝔽_2^n`, Mathlib's `Fin n → ZMod 2`
with coordinatewise operations, and its basis is the family of minimal idempotents `e_1, …, e_n`.
Its multiplication is that of `Catalogue.ProductsOfMatrixAlgebras` with all sizes `1`. -/

namespace Catalogue

open Module

/-- The finite Boolean ring `𝔽_2^n`, the product of `n` copies of the field with two elements,
isomorphic to the ring of the subsets of an `n`-element set with symmetric difference and
intersection. -/
abbrev FiniteBooleanRings (n : ℕ) : Type :=
  Fin n → ZMod 2

/-- The basis of minimal idempotents `e_1, …, e_n` of `𝔽_2^n`, the indicator vectors of the
singletons. -/
noncomputable def FiniteBooleanRings.basis (n : ℕ) : Basis (Fin n) (ZMod 2) (FiniteBooleanRings n) :=
  Pi.basisFun (ZMod 2) (Fin n)

end Catalogue
