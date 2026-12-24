import Catalogue.GeneralizedDihedralGroupAlgebras
import Catalogue.Properties.Families.GroupAndRepresentationAlgebras
import Catalogue.Properties.Support.GroupFamilies
import Catalogue.Properties.GeneralizedDihedralGroups

/-! The properties of the group algebras `R[\mathrm{Dih}(A)]` that the record O000761 asserts, for an abelian group `A`: each is
unital and associative over every commutative ring, semisimple over a field in which the order of
the group is not zero, by Maschke's theorem, and Frobenius over every field. The
group algebra is Mathlib's `MonoidAlgebra R G` of the group of record O000706, which is the
relationship `algebra-of` (`algebraOf`). -/

namespace Catalogue.GeneralizedDihedralGroupAlgebras

open Catalogue.Properties Catalogue.Properties.GroupFamilies GroupAndRepresentationAlgebras

variable (A : Type*) [AddCommGroup A]

/-- Let `R` be a commutative ring. Then the algebra `R[\mathrm{Dih}(A)]` of record O000761 is, as an `R`-algebra,
the group algebra of the group `\mathrm{Dih}(A)` of record O000706. -/
theorem algebraOf (R : Type*) [CommRing R] :
    Nonempty (GeneralizedDihedralGroupAlgebras A R ≃ₐ[R] MonoidAlgebra R (GeneralizedDihedralGroups A)) :=
  ⟨AlgEquiv.refl⟩

/-- Let `R` be a commutative ring. Then the group algebra `R[\mathrm{Dih}(A)]` is unital, with identity
`e_1`. -/
theorem isUnital (R : Type*) [CommRing R] : Properties.IsUnital (GeneralizedDihedralGroupAlgebras A R) :=
  monoidAlgebra_isUnital R _

/-- Let `R` be a commutative ring. Then the group algebra `R[\mathrm{Dih}(A)]` is associative. -/
theorem isAssociative (R : Type*) [CommRing R] : IsAssociative (GeneralizedDihedralGroupAlgebras A R) :=
  monoidAlgebra_isAssociative R _

/-- Let `A` be a finite abelian group, and let `F` be a field in which the order of the group `\mathrm{Dih}(A)` is not zero. Then the
group algebra `F[\mathrm{Dih}(A)]` is semisimple, by Maschke's theorem. -/
theorem isSemisimple [Fintype A] (F : Type*) [Field F] (h : (Nat.card (GeneralizedDihedralGroups A) : F) ≠ 0) :
    IsSemisimple (GeneralizedDihedralGroupAlgebras A F) := by
  have : Fintype (GeneralizedDihedralGroups A) := Fintype.ofFinite _
  exact monoidAlgebra_isSemisimple F _ (by rwa [Nat.card_eq_fintype_card] at h)

/-- Let `A` be a finite abelian group, and let `F` be a field. Then the group algebra `F[\mathrm{Dih}(A)]` is Frobenius, with the linear
form taking the coefficient of `e_1`. -/
theorem isFrobenius [Fintype A] (F : Type*) [Field F] : IsFrobenius F (GeneralizedDihedralGroupAlgebras A F) :=
  monoidAlgebra_isFrobenius F _

/-- Let `A` be a finite abelian group with `2a = 0` for every `a ∈ A`, and let `R` be a commutative
ring. Then the group algebra `R[Dih(A)]` is commutative. -/
theorem isCommutative [Finite A] (h : ∀ a : A, a + a = 0) (R : Type*) [CommRing R] :
    IsCommutative (GeneralizedDihedralGroupAlgebras A R) :=
  monoidAlgebra_isCommutative R _ (IsCommutative.comm (GeneralizedDihedralGroups.isCommutative A h))

end Catalogue.GeneralizedDihedralGroupAlgebras
