import Catalogue.BorelSubgroupAlgebrasOverFiniteFields
import Catalogue.Properties.Families.GroupAndRepresentationAlgebras
import Catalogue.Properties.Support.GroupFamilies
import Catalogue.Properties.BorelSubgroupsOverFiniteFields

/-! The properties of the group algebras `R[B_n(K)]` that the record O000770 asserts, for the Borel subgroup `B_n(K)` over a field `K`: each is
unital and associative over every commutative ring, semisimple over a field in which the order of
the group is not zero, by Maschke's theorem, and Frobenius over every field. The
group algebra is Mathlib's `MonoidAlgebra R G` of the group of record O000731, which is the
relationship `algebra-of` (`algebraOf`). -/

namespace Catalogue.BorelSubgroupAlgebrasOverFiniteFields

open Catalogue.Properties Catalogue.Properties.GroupFamilies GroupAndRepresentationAlgebras

variable (n : ℕ) (K : Type) [Field K]

/-- Let `R` be a commutative ring. Then the algebra `R[B_n(K)]` of record O000770 is, as an `R`-algebra,
the group algebra of the group `B_n(K)` of record O000731. -/
theorem algebraOf (R : Type*) [CommRing R] :
    Nonempty (BorelSubgroupAlgebrasOverFiniteFields n K R ≃ₐ[R] MonoidAlgebra R (BorelSubgroupsOverFiniteFields n K)) :=
  ⟨AlgEquiv.refl⟩

/-- Let `R` be a commutative ring. Then the group algebra `R[B_n(K)]` is unital, with identity
`e_1`. -/
theorem isUnital (R : Type*) [CommRing R] : Properties.IsUnital (BorelSubgroupAlgebrasOverFiniteFields n K R) :=
  monoidAlgebra_isUnital R _

/-- Let `R` be a commutative ring. Then the group algebra `R[B_n(K)]` is associative. -/
theorem isAssociative (R : Type*) [CommRing R] : IsAssociative (BorelSubgroupAlgebrasOverFiniteFields n K R) :=
  monoidAlgebra_isAssociative R _

/-- Let `K` be a finite field, and let `F` be a field in which the order of the group `B_n(K)` is not zero. Then the
group algebra `F[B_n(K)]` is semisimple, by Maschke's theorem. -/
theorem isSemisimple [Finite K] (F : Type*) [Field F] (h : (Nat.card (BorelSubgroupsOverFiniteFields n K) : F) ≠ 0) :
    IsSemisimple (BorelSubgroupAlgebrasOverFiniteFields n K F) := by
  have : Fintype (BorelSubgroupsOverFiniteFields n K) := Fintype.ofFinite _
  exact monoidAlgebra_isSemisimple F _ (by rwa [Nat.card_eq_fintype_card] at h)

/-- Let `K` be a finite field, and let `F` be a field. Then the group algebra `F[B_n(K)]` is Frobenius, with the linear
form taking the coefficient of `e_1`. -/
theorem isFrobenius [Finite K] (F : Type*) [Field F] : IsFrobenius F (BorelSubgroupAlgebrasOverFiniteFields n K F) :=
  monoidAlgebra_isFrobenius F _

/-- Let `K` be a field and `R` a commutative ring. Then the group algebra `R[B_1(K)]` is
commutative. -/
theorem isCommutative_one (R : Type*) [CommRing R] :
    IsCommutative (BorelSubgroupAlgebrasOverFiniteFields 1 K R) :=
  monoidAlgebra_isCommutative R _ (IsCommutative.comm (BorelSubgroupsOverFiniteFields.isCommutative_one K))

/-- Let `n ≥ 3`, let `K` be a field, and let `R` be a nonzero commutative ring. Then the group algebra
`R[B_n(K)]` is not commutative. -/
theorem not_isCommutative (hn : 3 ≤ n) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsCommutative (BorelSubgroupAlgebrasOverFiniteFields n K R) :=
  monoidAlgebra_not_isCommutative R _ (BorelSubgroupsOverFiniteFields.mul_ne n K hn)

end Catalogue.BorelSubgroupAlgebrasOverFiniteFields
