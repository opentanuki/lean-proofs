import Catalogue.FinitelyGeneratedAbelianGroups
import OpenTanuki.GroupTheory.FGAbelianAlgebra

/-! O000760 (Group algebras of finitely generated abelian groups). The group algebra of
`A := ℤ^r ⊕ ℤ/d_1 ⊕ ⋯ ⊕ ℤ/d_k` over a commutative ring `R` is the framework's
`OpenTanuki.GroupTheory.FGAbAlgebra R r d`, Mathlib's `MonoidAlgebra R` of the multiplicatively
written group `FGAb r d` of record O000701, with the product `e_g e_h := e_{gh}`. Its basis is
indexed by the elements of `A` itself, since `A` is infinite for `r ≥ 1`. -/

namespace Catalogue

/-- The basis `e_g` of `R[A]` indexed by the elements `g` of `A := ℤ^r ⊕ ℤ/d_1 ⊕ ⋯ ⊕ ℤ/d_k`. -/
noncomputable def FinitelyGeneratedAbelianGroupAlgebras.basis {k : ℕ} (r : ℕ) (d : Fin k → ℕ)
    (R : Type*) [CommRing R] :
    Module.Basis (FinitelyGeneratedAbelianGroups r d) R (OpenTanuki.GroupTheory.FGAbAlgebra R r d) :=
  MonoidAlgebra.basis _ R

end Catalogue
