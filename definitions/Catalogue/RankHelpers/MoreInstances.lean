import Catalogue.WreathRookMonoidAlgebras
import Catalogue.UpperTriangularMatrixAlgebras

/-! Two more objects with a finite basis in the catalogue, read as modules of finite rank over their
coefficient rings, so that `bilinearRank`, `algebraRank`, and `Module.finrank` apply to their maps
without further hypotheses.

The wreath rook monoid algebra `F[G ≀ R_n]` is a monoid algebra and so is free already by
`MonoidAlgebra.instFree`; its basis `e_m`, indexed by the finitely many elements `m ∈ G ≀ R_n`,
makes it finite. The upper triangular matrix algebra `T_n(R)` is a subalgebra of `M_n(R)`, and its
basis of matrix units `E_ij`, `i ≤ j`, makes it free and finite over every commutative ring `R`. -/

namespace Catalogue

open Module

/-! ### The wreath rook monoid algebras `F[G ≀ R_n]` -/

instance WreathRookMonoidAlgebras.instModuleFinite {G : Type*} [Group G] [DecidableEq G] (n : ℕ)
    {m : ℕ} (eG : Fin m ≃ G) (F : Type*) [Field F] :
    Module.Finite F (WreathRookMonoidAlgebras n eG F) :=
  .of_basis (WreathRookMonoidAlgebras.basis n eG F)

/-! ### The upper triangular matrix algebras `T_n(R)` -/

instance UpperTriangularMatrixAlgebras.instModuleFree (n : ℕ) (R : Type*) [CommRing R] :
    Module.Free R (UpperTriangularMatrixAlgebras n R) :=
  .of_basis (UpperTriangularMatrixAlgebras.basis n R)

instance UpperTriangularMatrixAlgebras.instModuleFinite (n : ℕ) (R : Type*) [CommRing R] :
    Module.Finite R (UpperTriangularMatrixAlgebras n R) :=
  .of_basis (UpperTriangularMatrixAlgebras.basis n R)

end Catalogue
