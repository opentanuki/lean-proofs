import Catalogue.FreeQuandles
import OpenTanuki.Structures.MagmaAlgebra

/-! The free quandle algebras: O000655 (Free quandle algebras).

The free quandle algebra `R[FQ_k]` over a commutative ring `R` with identity is the magma algebra
of the free quandle `FQ_k`: the free `R`-module with basis `[u]` for `u ∈ FQ_k` and the product
`[u][v] := [v⁻¹ u v]`. -/

namespace Catalogue

open OpenTanuki Structures Module

/-- The free quandle algebra `R[FQ_k]`: the magma algebra over `R` of the free quandle on `k`
generators. -/
abbrev FreeQuandleAlgebras (k : ℕ) (R : Type*) [CommRing R] : Type _ :=
  MagmaAlgebra R (FreeQuandles k)

/-- The basis `[u]` of `R[FQ_k]`, indexed by the elements `u` of the free quandle. -/
noncomputable def FreeQuandleAlgebras.basis (k : ℕ) (R : Type*) [CommRing R] :
    Basis (FreeQuandles k) R (FreeQuandleAlgebras k R) :=
  MonoidAlgebra.basis (FreeQuandles k) R

end Catalogue
