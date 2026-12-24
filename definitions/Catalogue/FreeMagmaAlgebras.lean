import Catalogue.FreeMagmas
import OpenTanuki.Structures.MagmaAlgebra

/-! The free magma algebras: O000631 (Free magma algebras).

The free magma algebra `R{X_k} := R[M_k]` over a commutative ring `R` with identity is the magma
algebra of the free magma `M_k`, Mathlib's `MonoidAlgebra` of `FreeMagma (Fin k)`: the free
`R`-module with basis `[u]` for the nonassociative words `u` and the product `[u][v] := [uv]`. -/

namespace Catalogue

open OpenTanuki Structures Module

/-- The free magma algebra `R{X_k}`: the magma algebra over `R` of the free magma on `k`
letters. -/
abbrev FreeMagmaAlgebras (k : ℕ) (R : Type*) [CommRing R] : Type _ :=
  MagmaAlgebra R (FreeMagmas k)

/-- The basis `[u]` of `R{X_k}`, indexed by the nonassociative words `u`. -/
noncomputable def FreeMagmaAlgebras.basis (k : ℕ) (R : Type*) [CommRing R] :
    Basis (FreeMagmas k) R (FreeMagmaAlgebras k R) :=
  MonoidAlgebra.basis (FreeMagmas k) R

end Catalogue
