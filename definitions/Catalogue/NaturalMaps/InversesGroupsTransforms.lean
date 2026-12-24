import Catalogue.Basic
import Catalogue.DihedralGroupAlgebras
import Catalogue.ElementaryAbelian2GroupAlgebras
import Catalogue.FiniteAbelianGroupAlgebras
import Catalogue.GreenAlgebrasCyclicPrimeOrder
import Catalogue.GroupAlgebras
import Catalogue.QuaternionGroupAlgebra
import Catalogue.SymmetricGroupAlgebras
import Catalogue.WreathProductGroupAlgebras

/-! Lean definitions of the inverse maps of unital associative algebras: M003610, M003615, M003616, M003636, M003637, M003638, M003639, M003640. Each is the rational map `x ↦ x⁻¹` in the coordinates
of the basis of its algebra over a field. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module Polynomial Finset

/-- Elementary abelian 2-group algebra inverse (M003610), `x ↦ x⁻¹` in the group algebras of elementary abelian 2-groups (O000009) over a field: the
coordinates of the inverse of the generic element in the basis of the algebra, as rational
functions of its coordinates. -/
noncomputable def elementaryAbelian2GroupAlgebraInverse (n : ℕ) (R : Type*) [Field R] :
    Fin (2 ^ n) → StraightLine.Division.RatFun (2 ^ n) R :=
  inverseRational (ElementaryAbelian2GroupAlgebras.basis n R)

/-- Group algebra inverse (M003615), `x ↦ x⁻¹` in the group algebras (O000124) over a field: the
coordinates of the inverse of the generic element in the basis of the algebra, as rational
functions of its coordinates. -/
noncomputable def groupAlgebraInverse (G : Type*) [Group G] [Fintype G] (R : Type*) [Field R] {N : ℕ} (e : G ≃ Fin N) :
    Fin N → StraightLine.Division.RatFun N R :=
  inverseRational (GroupAlgebras.basis G R e)

/-- Green algebra inverse for cyclic groups of prime order (M003616), `x ↦ x⁻¹` in the Green algebras of cyclic groups of prime order (O000125) over a field: the
coordinates of the inverse of the generic element in the basis of the algebra, as rational
functions of its coordinates. -/
noncomputable def greenAlgebraInverseForCyclicGroupsOfPrimeOrder (p : ℕ) [Fact p.Prime] (R : Type*) [Field R] :
    Fin p → StraightLine.Division.RatFun p R :=
  inverseRational (GreenAlgebrasCyclicPrimeOrder.basis p R)

/-- Finite abelian group algebra inverse (M003636), `x ↦ x⁻¹` in the group algebras of finite abelian groups (O000356) over a field: the
coordinates of the inverse of the generic element in the basis of the algebra, as rational
functions of its coordinates. -/
noncomputable def finiteAbelianGroupAlgebraInverse (d : ℕ) (n : Fin d → ℕ) [∀ i, NeZero (n i)] (R : Type*) [Field R] :
    Fin (∏ i, n i) → StraightLine.Division.RatFun (∏ i, n i) R :=
  inverseRational (FiniteAbelianGroupAlgebras.basis d n R)

/-- Group algebra inverse for the symmetric groups (M003637), `x ↦ x⁻¹` in the symmetric group algebras (O000357) over a field: the
coordinates of the inverse of the generic element in the basis of the algebra, as rational
functions of its coordinates. -/
noncomputable def groupAlgebraInverseForTheSymmetricGroups (n : ℕ) (R : Type*) [Field R] :
    Fin n.factorial → StraightLine.Division.RatFun n.factorial R :=
  inverseRational (SymmetricGroupAlgebras.basis n R)

/-- Group algebra inverse for the dihedral groups (M003638), `x ↦ x⁻¹` in the dihedral group algebras (O000358) over a field: the
coordinates of the inverse of the generic element in the basis of the algebra, as rational
functions of its coordinates. -/
noncomputable def groupAlgebraInverseForTheDihedralGroups (N : ℕ) [NeZero N] (R : Type*) [Field R] :
    Fin (2 * N) → StraightLine.Division.RatFun (2 * N) R :=
  inverseRational (DihedralGroupAlgebras.basis N R)

/-- Group algebra inverse for the quaternion group (M003639), `x ↦ x⁻¹` in the group algebra of the quaternion group (O000359) over a field: the
coordinates of the inverse of the generic element in the basis of the algebra, as rational
functions of its coordinates. -/
noncomputable def groupAlgebraInverseForTheQuaternionGroup (R : Type*) [Field R] :
    Fin 8 → StraightLine.Division.RatFun 8 R :=
  inverseRational (QuaternionGroupAlgebra.basis R)

/-- Group algebra inverse for wreath products (M003640), `x ↦ x⁻¹` in the group algebras of wreath products (O000360) over a field: the
coordinates of the inverse of the generic element in the basis of the algebra, as rational
functions of its coordinates. -/
noncomputable def groupAlgebraInverseForWreathProducts (G : Type*) [Group G] [Fintype G] (n : ℕ) (R : Type*) [Field R] {m : ℕ} (e : G ≃ Fin m) :
    Fin (m ^ n * n.factorial) → StraightLine.Division.RatFun (m ^ n * n.factorial) R :=
  inverseRational (WreathProductGroupAlgebras.basis G n R e)

end Catalogue
