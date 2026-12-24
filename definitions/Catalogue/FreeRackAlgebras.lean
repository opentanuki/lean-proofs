import Catalogue.FreeRacks
import OpenTanuki.Structures.MagmaAlgebra

/-! The free rack algebras: O000653 (Free rack algebras).

The free rack algebra `R[FR_k]` over a commutative ring `R` with identity is the magma algebra of
the free rack `FR_k`: the free `R`-module with basis `[x]` for `x ∈ FR_k` and the product
`[x][y] := [x ▷ y]`. -/

namespace Catalogue

open OpenTanuki Structures Module

/-- The free rack algebra `R[FR_k]`: the magma algebra over `R` of the free rack on `k`
generators. -/
abbrev FreeRackAlgebras (k : ℕ) (R : Type*) [CommRing R] : Type _ :=
  MagmaAlgebra R (FreeRacks k)

/-- The basis `[x]` of `R[FR_k]`, indexed by the elements `x` of the free rack. -/
noncomputable def FreeRackAlgebras.basis (k : ℕ) (R : Type*) [CommRing R] :
    Basis (FreeRacks k) R (FreeRackAlgebras k R) :=
  MonoidAlgebra.basis (FreeRacks k) R

end Catalogue
