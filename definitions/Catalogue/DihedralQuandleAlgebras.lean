import Catalogue.DihedralQuandles
import OpenTanuki.Structures.MagmaAlgebra

/-! The dihedral quandle algebras: O000651 (Dihedral quandle algebras).

The quandle algebra `F[Dih_n]` of the dihedral quandle over a field `F` is the magma algebra of
`Dih_n`, the vector space with basis `e_0, …, e_{n-1}`, in this order, and the product
`e_x e_y := e_{2y - x}` with indices modulo `n`. -/

namespace Catalogue

open OpenTanuki Structures Module

/-- The quandle algebra `F[Dih_n]` of the dihedral quandle over a field `F`. -/
abbrev DihedralQuandleAlgebras (n : ℕ) (F : Type*) [Field F] : Type _ :=
  MagmaAlgebra F (DihedralQuandles n)

/-- The basis `e_0, …, e_{n-1}` of `F[Dih_n]`, with `e_x` at the index `x`. -/
noncomputable def DihedralQuandleAlgebras.basis (n : ℕ) [NeZero n] (F : Type*) [Field F] :
    Basis (Fin n) F (DihedralQuandleAlgebras n F) :=
  MagmaAlgebra.basis F (DihedralQuandles n) (DihedralQuandles.equivFin n)

end Catalogue
