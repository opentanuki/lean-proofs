import Catalogue.SpecialLinearGroupAlgebrasOverFiniteFields
import Catalogue.Properties.Families.GroupAndRepresentationAlgebras
import Catalogue.Properties.Support.GroupFamilies
import Catalogue.Properties.SpecialLinearGroupsOverFiniteFields

/-! The properties of the group algebras `R[\mathrm{SL}_n(K)]` that the record O000769 asserts, for the special linear group `SL_n(K)` over a field `K`: each is
unital and associative over every commutative ring, semisimple over a field in which the order of
the group is not zero, by Maschke's theorem, and Frobenius over every field. The
group algebra is Mathlib's `MonoidAlgebra R G` of the group of record O000730, which is the
relationship `algebra-of` (`algebraOf`). -/

namespace Catalogue.SpecialLinearGroupAlgebrasOverFiniteFields

open Catalogue.Properties Catalogue.Properties.GroupFamilies GroupAndRepresentationAlgebras

variable (n : ℕ) (K : Type) [Field K]

/-- Let `R` be a commutative ring. Then the algebra `R[\mathrm{SL}_n(K)]` of record O000769 is, as an `R`-algebra,
the group algebra of the group `\mathrm{SL}_n(K)` of record O000730. -/
theorem algebraOf (R : Type*) [CommRing R] :
    Nonempty (SpecialLinearGroupAlgebrasOverFiniteFields n K R ≃ₐ[R] MonoidAlgebra R (SpecialLinearGroupsOverFiniteFields n K)) :=
  ⟨AlgEquiv.refl⟩

/-- Let `R` be a commutative ring. Then the group algebra `R[\mathrm{SL}_n(K)]` is unital, with identity
`e_1`. -/
theorem isUnital (R : Type*) [CommRing R] : Properties.IsUnital (SpecialLinearGroupAlgebrasOverFiniteFields n K R) :=
  monoidAlgebra_isUnital R _

/-- Let `R` be a commutative ring. Then the group algebra `R[\mathrm{SL}_n(K)]` is associative. -/
theorem isAssociative (R : Type*) [CommRing R] : IsAssociative (SpecialLinearGroupAlgebrasOverFiniteFields n K R) :=
  monoidAlgebra_isAssociative R _

/-- Let `K` be a finite field, and let `F` be a field in which the order of the group `\mathrm{SL}_n(K)` is not zero. Then the
group algebra `F[\mathrm{SL}_n(K)]` is semisimple, by Maschke's theorem. -/
theorem isSemisimple [Finite K] (F : Type*) [Field F] (h : (Nat.card (SpecialLinearGroupsOverFiniteFields n K) : F) ≠ 0) :
    IsSemisimple (SpecialLinearGroupAlgebrasOverFiniteFields n K F) := by
  have : Fintype (SpecialLinearGroupsOverFiniteFields n K) := Fintype.ofFinite _
  exact monoidAlgebra_isSemisimple F _ (by rwa [Nat.card_eq_fintype_card] at h)

/-- Let `K` be a finite field, and let `F` be a field. Then the group algebra `F[\mathrm{SL}_n(K)]` is Frobenius, with the linear
form taking the coefficient of `e_1`. -/
theorem isFrobenius [Finite K] (F : Type*) [Field F] : IsFrobenius F (SpecialLinearGroupAlgebrasOverFiniteFields n K F) :=
  monoidAlgebra_isFrobenius F _

/-- Let `K` be a field and `R` a commutative ring. Then the group algebra `R[SL_1(K)]` of the trivial
group is commutative. -/
theorem isCommutative_one (R : Type*) [CommRing R] :
    IsCommutative (SpecialLinearGroupAlgebrasOverFiniteFields 1 K R) :=
  monoidAlgebra_isCommutative R _ (IsCommutative.comm (SpecialLinearGroupsOverFiniteFields.isCommutative_one K))

/-- Let `n ≥ 2`, let `K` be a field, and let `R` be a nonzero commutative ring. Then the group algebra
`R[SL_n(K)]` is not commutative. -/
theorem not_isCommutative (hn : 2 ≤ n) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsCommutative (SpecialLinearGroupAlgebrasOverFiniteFields n K R) :=
  monoidAlgebra_not_isCommutative R _ (SpecialLinearGroupsOverFiniteFields.mul_ne n K hn)

end Catalogue.SpecialLinearGroupAlgebrasOverFiniteFields
