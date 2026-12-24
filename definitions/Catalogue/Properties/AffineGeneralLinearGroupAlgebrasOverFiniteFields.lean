import Catalogue.AffineGeneralLinearGroupAlgebrasOverFiniteFields
import Catalogue.Properties.Families.GroupAndRepresentationAlgebras
import Catalogue.Properties.Support.GroupFamilies
import Catalogue.Properties.AffineGeneralLinearGroupsOverFiniteFields
import Catalogue.AffineGroupsOfTheLine

/-! The properties of the group algebras `R[\mathrm{AGL}_n(K)]` that the record O000777 asserts, for the affine general linear group `AGL_n(K)` over a field `K`: each is
unital and associative over every commutative ring, semisimple over a field in which the order of
the group is not zero, by Maschke's theorem, and Frobenius over every field. The
group algebra is Mathlib's `MonoidAlgebra R G` of the group of record O000738, which is the
relationship `algebra-of` (`algebraOf`). -/

namespace Catalogue.AffineGeneralLinearGroupAlgebrasOverFiniteFields

open Catalogue.Properties Catalogue.Properties.GroupFamilies GroupAndRepresentationAlgebras

variable (n : ℕ) (K : Type) [Field K]

/-- Let `R` be a commutative ring. Then the algebra `R[\mathrm{AGL}_n(K)]` of record O000777 is, as an `R`-algebra,
the group algebra of the group `\mathrm{AGL}_n(K)` of record O000738. -/
theorem algebraOf (R : Type*) [CommRing R] :
    Nonempty (AffineGeneralLinearGroupAlgebrasOverFiniteFields n K R ≃ₐ[R] MonoidAlgebra R (AffineGeneralLinearGroupsOverFiniteFields n K)) :=
  ⟨AlgEquiv.refl⟩

/-- Let `R` be a commutative ring. Then the group algebra `R[\mathrm{AGL}_n(K)]` is unital, with identity
`e_1`. -/
theorem isUnital (R : Type*) [CommRing R] : Properties.IsUnital (AffineGeneralLinearGroupAlgebrasOverFiniteFields n K R) :=
  monoidAlgebra_isUnital R _

/-- Let `R` be a commutative ring. Then the group algebra `R[\mathrm{AGL}_n(K)]` is associative. -/
theorem isAssociative (R : Type*) [CommRing R] : IsAssociative (AffineGeneralLinearGroupAlgebrasOverFiniteFields n K R) :=
  monoidAlgebra_isAssociative R _

/-- Let `K` be a finite field, and let `F` be a field in which the order of the group `\mathrm{AGL}_n(K)` is not zero. Then the
group algebra `F[\mathrm{AGL}_n(K)]` is semisimple, by Maschke's theorem. -/
theorem isSemisimple [Finite K] (F : Type*) [Field F] (h : (Nat.card (AffineGeneralLinearGroupsOverFiniteFields n K) : F) ≠ 0) :
    IsSemisimple (AffineGeneralLinearGroupAlgebrasOverFiniteFields n K F) := by
  have : Fintype (AffineGeneralLinearGroupsOverFiniteFields n K) := Fintype.ofFinite _
  exact monoidAlgebra_isSemisimple F _ (by rwa [Nat.card_eq_fintype_card] at h)

/-- Let `K` be a finite field, and let `F` be a field. Then the group algebra `F[\mathrm{AGL}_n(K)]` is Frobenius, with the linear
form taking the coefficient of `e_1`. -/
theorem isFrobenius [Finite K] (F : Type*) [Field F] : IsFrobenius F (AffineGeneralLinearGroupAlgebrasOverFiniteFields n K F) :=
  monoidAlgebra_isFrobenius F _

/-- Let `K` be a field and `R` a commutative ring. Then the group algebra `R[AGL_1(K)]` of record
O000777 for `n = 1` is the group algebra of the affine group `AGL_1(K)` of record O000715. -/
theorem algebraOf_line (R : Type*) [CommRing R] :
    Nonempty (AffineGeneralLinearGroupAlgebrasOverFiniteFields 1 K R ≃ₐ[R]
      MonoidAlgebra R (AffineGroupsOfTheLine K)) := ⟨AlgEquiv.refl⟩

/-- Let `n ≥ 2`, let `K` be a field, and let `R` be a nonzero commutative ring. Then the group algebra
`R[AGL_n(K)]` is not commutative. -/
theorem not_isCommutative (hn : 2 ≤ n) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsCommutative (AffineGeneralLinearGroupAlgebrasOverFiniteFields n K R) := fun h =>
  AffineGeneralLinearGroupsOverFiniteFields.not_isCommutative n K hn (isCommutative_of_comm fun g g' => by
    by_contra hne
    exact monoidAlgebra_not_isCommutative R _ hne h)

end Catalogue.AffineGeneralLinearGroupAlgebrasOverFiniteFields
