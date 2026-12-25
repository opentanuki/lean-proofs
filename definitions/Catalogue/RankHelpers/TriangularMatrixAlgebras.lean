import Catalogue.UpperTriangularMatrixAlgebras
import Catalogue.StrictlyUpperTriangularMatrixAlgebras
import Catalogue.TwoBlockUpperTriangularMatrixAlgebras

/-! The algebras of upper triangular, strictly upper triangular, and two-block upper triangular
matrices over a commutative ring `R` are free `R`-modules of finite rank, with their bases of
matrix units. These instances give their products and commutators a tensor rank over every
commutative ring, not only over fields. -/

namespace OpenTanuki.Phase1

open Catalogue

/-- `T_n(R)` is a finitely generated `R`-module, with the matrix units `E_ij`, `i ≤ j`. -/
noncomputable instance upperTriangular_finite (n : ℕ) (R : Type*) [CommRing R] :
    Module.Finite R (UpperTriangularMatrixAlgebras n R) :=
  Module.Finite.of_basis (UpperTriangularMatrixAlgebras.basis n R)

/-- `T_n(R)` is a free `R`-module, with the matrix units `E_ij`, `i ≤ j`. -/
noncomputable instance upperTriangular_free (n : ℕ) (R : Type*) [CommRing R] :
    Module.Free R (UpperTriangularMatrixAlgebras n R) :=
  Module.Free.of_basis (UpperTriangularMatrixAlgebras.basis n R)

/-- `N_n(R)` is a finitely generated `R`-module, with the matrix units `E_ij`, `i < j`. -/
noncomputable instance strictlyUpperTriangular_finite (n : ℕ) (R : Type*) [CommRing R] :
    Module.Finite R (StrictlyUpperTriangularMatrixAlgebras n R) :=
  Module.Finite.of_basis (StrictlyUpperTriangularMatrixAlgebras.basis n R)

/-- `N_n(R)` is a free `R`-module, with the matrix units `E_ij`, `i < j`. -/
noncomputable instance strictlyUpperTriangular_free (n : ℕ) (R : Type*) [CommRing R] :
    Module.Free R (StrictlyUpperTriangularMatrixAlgebras n R) :=
  Module.Free.of_basis (StrictlyUpperTriangularMatrixAlgebras.basis n R)

/-- `T_{a,b}(R)` is a finitely generated `R`-module, with the matrix units outside the lower left
block. -/
noncomputable instance twoBlockUpperTriangular_finite (a b : ℕ) (R : Type*) [CommRing R] :
    Module.Finite R (TwoBlockUpperTriangularMatrixAlgebras a b R) :=
  Module.Finite.of_basis (TwoBlockUpperTriangularMatrixAlgebras.basis a b R)

/-- `T_{a,b}(R)` is a free `R`-module, with the matrix units outside the lower left block. -/
noncomputable instance twoBlockUpperTriangular_free (a b : ℕ) (R : Type*) [CommRing R] :
    Module.Free R (TwoBlockUpperTriangularMatrixAlgebras a b R) :=
  Module.Free.of_basis (TwoBlockUpperTriangularMatrixAlgebras.basis a b R)

end OpenTanuki.Phase1
