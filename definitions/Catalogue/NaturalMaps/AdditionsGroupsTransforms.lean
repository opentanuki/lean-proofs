import Catalogue.Support.NaturalMaps
import Catalogue.DihedralGroupAlgebras
import Catalogue.ElementaryAbelian2GroupAlgebras
import Catalogue.FiniteAbelianGroupAlgebras
import Catalogue.GreenAlgebrasCyclicPrimeOrder
import Catalogue.GroupAlgebras
import Catalogue.QuaternionGroupAlgebra
import Catalogue.SymmetricGroupAlgebras
import Catalogue.WreathProductGroupAlgebras

/-! Lean definitions of the addition maps of the group algebras: M003423 (Elementary abelian 2-group algebra addition), M003452 (Group algebra addition), M003453 (Green algebra addition for cyclic groups of prime order), M003588 (Finite abelian group algebra addition), M003589 (Group algebra addition for the symmetric groups), M003590 (Group algebra addition for the dihedral groups), M003591 (Group algebra addition for the quaternion group), M003592 (Group algebra addition for wreath products). Each map is the polynomial
map `(x, y) ↦ x + y` in the coordinates of the basis of its algebra. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module Polynomial Finset

/-- Elementary abelian 2-group algebra addition (M003423), `(x, y) ↦ x + y` in the group algebras of elementary abelian 2-groups (O000009):
output coordinate `k` is `x_k + y_k` in the basis `ElementaryAbelian2GroupAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def elementaryAbelian2GroupAlgebraAddition (n : ℕ) (R : Type*) [CommRing R] :
    Fin (2 ^ n) → MvPolynomial (Fin ((2 ^ n) + (2 ^ n))) R :=
  basisAddition (ElementaryAbelian2GroupAlgebras.basis n R)

/-- Group algebra addition (M003452), `(x, y) ↦ x + y` in the group algebras (O000124):
output coordinate `k` is `x_k + y_k` in the basis `GroupAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def groupAlgebraAddition (G : Type*) [Group G] [Fintype G] (R : Type*) [CommRing R] {N : ℕ} (e : G ≃ Fin N) :
    Fin N → MvPolynomial (Fin (N + N)) R :=
  basisAddition (GroupAlgebras.basis G R e)

/-- Green algebra addition for cyclic groups of prime order (M003453), `(x, y) ↦ x + y` in the Green algebras of cyclic groups of prime order (O000125):
output coordinate `k` is `x_k + y_k` in the basis `GreenAlgebrasCyclicPrimeOrder.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def greenAlgebraAdditionForCyclicGroupsOfPrimeOrder (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] :
    Fin p → MvPolynomial (Fin (p + p)) R :=
  basisAddition (GreenAlgebrasCyclicPrimeOrder.basis p R)

/-- Finite abelian group algebra addition (M003588), `(x, y) ↦ x + y` in the group algebras of finite abelian groups (O000356):
output coordinate `k` is `x_k + y_k` in the basis `FiniteAbelianGroupAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def finiteAbelianGroupAlgebraAddition (d : ℕ) (n : Fin d → ℕ) [∀ i, NeZero (n i)] (R : Type*) [CommRing R] :
    Fin (∏ i, n i) → MvPolynomial (Fin ((∏ i, n i) + (∏ i, n i))) R :=
  basisAddition (FiniteAbelianGroupAlgebras.basis d n R)

/-- Group algebra addition for the symmetric groups (M003589), `(x, y) ↦ x + y` in the symmetric group algebras (O000357):
output coordinate `k` is `x_k + y_k` in the basis `SymmetricGroupAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def groupAlgebraAdditionForTheSymmetricGroups (n : ℕ) (R : Type*) [CommRing R] :
    Fin n.factorial → MvPolynomial (Fin (n.factorial + n.factorial)) R :=
  basisAddition (SymmetricGroupAlgebras.basis n R)

/-- Group algebra addition for the dihedral groups (M003590), `(x, y) ↦ x + y` in the dihedral group algebras (O000358):
output coordinate `k` is `x_k + y_k` in the basis `DihedralGroupAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def groupAlgebraAdditionForTheDihedralGroups (N : ℕ) [NeZero N] (R : Type*) [CommRing R] :
    Fin (2 * N) → MvPolynomial (Fin ((2 * N) + (2 * N))) R :=
  basisAddition (DihedralGroupAlgebras.basis N R)

/-- Group algebra addition for the quaternion group (M003591), `(x, y) ↦ x + y` in the group algebra of the quaternion group (O000359):
output coordinate `k` is `x_k + y_k` in the basis `QuaternionGroupAlgebra.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def groupAlgebraAdditionForTheQuaternionGroup (R : Type*) [CommRing R] :
    Fin 8 → MvPolynomial (Fin (8 + 8)) R :=
  basisAddition (QuaternionGroupAlgebra.basis R)

/-- Group algebra addition for wreath products (M003592), `(x, y) ↦ x + y` in the group algebras of wreath products (O000360):
output coordinate `k` is `x_k + y_k` in the basis `WreathProductGroupAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def groupAlgebraAdditionForWreathProducts (G : Type*) [Group G] [Fintype G] (n : ℕ) (R : Type*) [CommRing R] {m : ℕ} (e : G ≃ Fin m) :
    Fin (m ^ n * n.factorial) → MvPolynomial (Fin ((m ^ n * n.factorial) + (m ^ n * n.factorial))) R :=
  basisAddition (WreathProductGroupAlgebras.basis G n R e)

end Catalogue
