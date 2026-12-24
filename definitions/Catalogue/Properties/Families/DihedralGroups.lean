import Catalogue.DihedralGroupAlgebras
import Catalogue.QuaternionGroupAlgebra
import Catalogue.DihedralGroups
import Catalogue.GeneralizedQuaternionGroups

/-! The relationships `algebra-of` of the group algebras of the dihedral, dicyclic, and generalized
quaternion groups of records O000705, O000707, and O000708 whose algebras are older records: the
dihedral group algebras of record O000358 and the group algebra of the quaternion unit group `Q_8`
of record O000359. Each is, as an `R`-algebra, Mathlib's `MonoidAlgebra R G` of the group. -/

namespace Catalogue.Properties.DihedralGroups

open Catalogue

/-- Let `R` be a commutative ring. Then the dihedral group algebra `R[D_N]` of record O000358 is the
group algebra of the dihedral group `D_N` of record O000705. -/
theorem dihedralGroupAlgebras_algebraOf (N : ℕ) (R : Type*) [CommRing R] :
    Nonempty (DihedralGroupAlgebras N R ≃ₐ[R] MonoidAlgebra R (DihedralGroups N)) := ⟨AlgEquiv.refl⟩

/-- Let `R` be a commutative ring. Then the group algebra `R[Q_8]` of record O000359 is the group
algebra of the dicyclic group `Dic_2` of record O000707. -/
theorem quaternionGroupAlgebra_algebraOf_dicyclic (R : Type*) [CommRing R] :
    Nonempty (QuaternionGroupAlgebra R ≃ₐ[R] MonoidAlgebra R (DicyclicGroups 2)) := ⟨AlgEquiv.refl⟩

/-- Let `R` be a commutative ring. Then the group algebra `R[Q_8]` of record O000359 is the group
algebra of the generalized quaternion group `Q_8 = Q_{2^3}` of record O000708. -/
theorem quaternionGroupAlgebra_algebraOf_generalizedQuaternion (R : Type*) [CommRing R] :
    Nonempty (QuaternionGroupAlgebra R ≃ₐ[R] MonoidAlgebra R (GeneralizedQuaternionGroups 3)) :=
  ⟨AlgEquiv.refl⟩

end Catalogue.Properties.DihedralGroups
