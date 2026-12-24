import Catalogue.OddDimensionalOrthogonalGroupAlgebrasOverFiniteFields
import Catalogue.Properties.Families.GroupAndRepresentationAlgebras
import Catalogue.Properties.Support.GroupFamilies
import Catalogue.Properties.OddDimensionalOrthogonalGroupsOverFiniteFields

/-! The properties of the group algebras `R[\mathrm{O}_{2n+1}(K)]` that the record O000773 asserts, for the orthogonal group `O_{2n+1}(K)` over a field `K`: each is
unital and associative over every commutative ring, semisimple over a field in which the order of
the group is not zero, by Maschke's theorem, Frobenius over every field, and, for `n ≥ 1`, not
commutative over a nonzero commutative ring, since the group is not abelian. The
group algebra is Mathlib's `MonoidAlgebra R G` of the group of record O000734, which is the
relationship `algebra-of` (`algebraOf`). -/

namespace Catalogue.OddDimensionalOrthogonalGroupAlgebrasOverFiniteFields

open Catalogue.Properties Catalogue.Properties.GroupFamilies GroupAndRepresentationAlgebras

variable (n : ℕ) (K : Type) [Field K]

/-- Let `R` be a commutative ring. Then the algebra `R[\mathrm{O}_{2n+1}(K)]` of record O000773 is, as an `R`-algebra,
the group algebra of the group `\mathrm{O}_{2n+1}(K)` of record O000734. -/
theorem algebraOf (R : Type*) [CommRing R] :
    Nonempty (OddDimensionalOrthogonalGroupAlgebrasOverFiniteFields n K R ≃ₐ[R] MonoidAlgebra R (OddDimensionalOrthogonalGroupsOverFiniteFields n K)) :=
  ⟨AlgEquiv.refl⟩

/-- Let `R` be a commutative ring. Then the group algebra `R[\mathrm{O}_{2n+1}(K)]` is unital, with identity
`e_1`. -/
theorem isUnital (R : Type*) [CommRing R] : Properties.IsUnital (OddDimensionalOrthogonalGroupAlgebrasOverFiniteFields n K R) :=
  monoidAlgebra_isUnital R _

/-- Let `R` be a commutative ring. Then the group algebra `R[\mathrm{O}_{2n+1}(K)]` is associative. -/
theorem isAssociative (R : Type*) [CommRing R] : IsAssociative (OddDimensionalOrthogonalGroupAlgebrasOverFiniteFields n K R) :=
  monoidAlgebra_isAssociative R _

/-- Let `K` be a finite field, and let `F` be a field in which the order of the group `\mathrm{O}_{2n+1}(K)` is not zero. Then the
group algebra `F[\mathrm{O}_{2n+1}(K)]` is semisimple, by Maschke's theorem. -/
theorem isSemisimple [Finite K] (F : Type*) [Field F] (h : (Nat.card (OddDimensionalOrthogonalGroupsOverFiniteFields n K) : F) ≠ 0) :
    IsSemisimple (OddDimensionalOrthogonalGroupAlgebrasOverFiniteFields n K F) := by
  have : Fintype (OddDimensionalOrthogonalGroupsOverFiniteFields n K) := Fintype.ofFinite _
  exact monoidAlgebra_isSemisimple F _ (by rwa [Nat.card_eq_fintype_card] at h)

/-- Let `K` be a finite field, and let `F` be a field. Then the group algebra `F[\mathrm{O}_{2n+1}(K)]` is Frobenius, with the linear
form taking the coefficient of `e_1`. -/
theorem isFrobenius [Finite K] (F : Type*) [Field F] : IsFrobenius F (OddDimensionalOrthogonalGroupAlgebrasOverFiniteFields n K F) :=
  monoidAlgebra_isFrobenius F _

/-- Let `n ≥ 1`, let `K` be a field, and let `R` be a nonzero commutative ring. Then the group algebra
`R[O_{2n+1}(K)]` is not commutative, since the group `O_{2n+1}(K)` is not abelian. -/
theorem not_isCommutative (hn : 1 ≤ n) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsCommutative (OddDimensionalOrthogonalGroupAlgebrasOverFiniteFields n K R) := by
  obtain ⟨a, b, hab⟩ : ∃ a b : OddDimensionalOrthogonalGroupsOverFiniteFields n K, a * b ≠ b * a := by
    by_contra h
    exact OddDimensionalOrthogonalGroupsOverFiniteFields.not_isCommutative n K hn
      (isCommutative_of_comm fun a b => not_not.1 fun hab => h ⟨a, b, hab⟩)
  exact monoidAlgebra_not_isCommutative R _ hab

end Catalogue.OddDimensionalOrthogonalGroupAlgebrasOverFiniteFields
