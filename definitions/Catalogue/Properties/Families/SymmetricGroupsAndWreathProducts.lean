import Catalogue.SymmetricGroupAlgebras
import Catalogue.WreathProductGroupAlgebras
import Catalogue.SymmetricGroups
import Catalogue.HyperoctahedralGroups

/-! The relationships `algebra-of` of the group algebras of the symmetric groups, the wreath products,
and the hyperoctahedral groups of records O000717, O000718, and O000719, whose algebras are older
records: the symmetric group algebras of record O000357 and the group algebras of wreath products of
record O000360. Each is, as an `R`-algebra, Mathlib's `MonoidAlgebra R G` of the group. -/

namespace Catalogue.Properties.SymmetricGroupsAndWreathProducts

open Catalogue

/-- Let `R` be a commutative ring. Then the symmetric group algebra `R[S_n]` of record O000357 is the
group algebra of the symmetric group `S_n` of record O000717. -/
theorem symmetricGroupAlgebras_algebraOf (n : ℕ) (R : Type*) [CommRing R] :
    Nonempty (SymmetricGroupAlgebras n R ≃ₐ[R] MonoidAlgebra R (SymmetricGroups n)) := ⟨AlgEquiv.refl⟩

/-- Let `G` be a finite group and `R` a commutative ring. Then the group algebra `R[G ≀ S_n]` of record
O000360 is the group algebra of the wreath product `G ≀ S_n` of record O000718. -/
theorem wreathProductGroupAlgebras_algebraOf (G : Type*) [Group G] [Fintype G] (n : ℕ)
    (R : Type*) [CommRing R] :
    Nonempty (WreathProductGroupAlgebras G n R ≃ₐ[R] MonoidAlgebra R (WreathProduct G n)) :=
  ⟨AlgEquiv.refl⟩

/-- Let `R` be a commutative ring. Then the group algebra `R[C_2 ≀ S_n]` of record O000360 for the
cyclic group `G = C_2` is the group algebra of the hyperoctahedral group `W(B_n)` of record
O000719. -/
theorem wreathProductGroupAlgebras_algebraOf_hyperoctahedral (n : ℕ) (R : Type*) [CommRing R] :
    Nonempty (WreathProductGroupAlgebras (CyclicGroups 2) n R ≃ₐ[R]
      MonoidAlgebra R (HyperoctahedralGroups n)) := ⟨AlgEquiv.refl⟩

end Catalogue.Properties.SymmetricGroupsAndWreathProducts
