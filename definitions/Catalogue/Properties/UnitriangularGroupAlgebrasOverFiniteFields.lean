import Catalogue.UnitriangularGroupAlgebrasOverFiniteFields
import Catalogue.Properties.Families.GroupAndRepresentationAlgebras
import Catalogue.Properties.Support.GroupFamilies
import Catalogue.Properties.UnitriangularGroupsOverFiniteFields

/-! The properties of the group algebras `R[\mathrm{UT}_n(K)]` that the record O000765 asserts, for the unitriangular group `UT_n(K)` over a field `K`: each is
unital and associative over every commutative ring, semisimple over a field in which the order of
the group is not zero, by Maschke's theorem, and Frobenius over every field. The
group algebra is Mathlib's `MonoidAlgebra R G` of the group of record O000713, which is the
relationship `algebra-of` (`algebraOf`). -/

namespace Catalogue.UnitriangularGroupAlgebrasOverFiniteFields

open Catalogue.Properties Catalogue.Properties.GroupFamilies GroupAndRepresentationAlgebras

variable (n : ℕ) (K : Type) [Field K]

/-- Let `R` be a commutative ring. Then the algebra `R[\mathrm{UT}_n(K)]` of record O000765 is, as an `R`-algebra,
the group algebra of the group `\mathrm{UT}_n(K)` of record O000713. -/
theorem algebraOf (R : Type*) [CommRing R] :
    Nonempty (UnitriangularGroupAlgebrasOverFiniteFields n K R ≃ₐ[R] MonoidAlgebra R (UnitriangularGroupsOverFiniteFields n K)) :=
  ⟨AlgEquiv.refl⟩

/-- Let `R` be a commutative ring. Then the group algebra `R[\mathrm{UT}_n(K)]` is unital, with identity
`e_1`. -/
theorem isUnital (R : Type*) [CommRing R] : Properties.IsUnital (UnitriangularGroupAlgebrasOverFiniteFields n K R) :=
  monoidAlgebra_isUnital R _

/-- Let `R` be a commutative ring. Then the group algebra `R[\mathrm{UT}_n(K)]` is associative. -/
theorem isAssociative (R : Type*) [CommRing R] : IsAssociative (UnitriangularGroupAlgebrasOverFiniteFields n K R) :=
  monoidAlgebra_isAssociative R _

/-- Let `K` be a finite field, and let `F` be a field in which the order of the group `\mathrm{UT}_n(K)` is not zero. Then the
group algebra `F[\mathrm{UT}_n(K)]` is semisimple, by Maschke's theorem. -/
theorem isSemisimple [Finite K] (F : Type*) [Field F] (h : (Nat.card (UnitriangularGroupsOverFiniteFields n K) : F) ≠ 0) :
    IsSemisimple (UnitriangularGroupAlgebrasOverFiniteFields n K F) := by
  have : Fintype (UnitriangularGroupsOverFiniteFields n K) := Fintype.ofFinite _
  exact monoidAlgebra_isSemisimple F _ (by rwa [Nat.card_eq_fintype_card] at h)

/-- Let `K` be a finite field, and let `F` be a field. Then the group algebra `F[\mathrm{UT}_n(K)]` is Frobenius, with the linear
form taking the coefficient of `e_1`. -/
theorem isFrobenius [Finite K] (F : Type*) [Field F] : IsFrobenius F (UnitriangularGroupAlgebrasOverFiniteFields n K F) :=
  monoidAlgebra_isFrobenius F _

/-- Let `1 ≤ n ≤ 2`, let `K` be a field, and let `R` be a commutative ring. Then the group algebra
`R[UT_n(K)]` is commutative. -/
theorem isCommutative (hn1 : 1 ≤ n) (hn : n ≤ 2) (R : Type*) [CommRing R] :
    IsCommutative (UnitriangularGroupAlgebrasOverFiniteFields n K R) :=
  monoidAlgebra_isCommutative R _
    (IsCommutative.comm (UnitriangularGroupsOverFiniteFields.isCommutative n K hn1 hn))

/-- Let `n ≥ 3`, let `K` be a field, and let `R` be a nonzero commutative ring. Then the group algebra
`R[UT_n(K)]` is not commutative. -/
theorem not_isCommutative (hn : 3 ≤ n) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsCommutative (UnitriangularGroupAlgebrasOverFiniteFields n K R) :=
  monoidAlgebra_not_isCommutative R _ (UnitriangularGroupsOverFiniteFields.u_mul_ne n K hn)

end Catalogue.UnitriangularGroupAlgebrasOverFiniteFields
