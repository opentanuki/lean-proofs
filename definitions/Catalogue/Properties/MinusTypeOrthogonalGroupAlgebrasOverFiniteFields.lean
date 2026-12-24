import Catalogue.MinusTypeOrthogonalGroupAlgebrasOverFiniteFields
import Catalogue.Properties.Families.GroupAndRepresentationAlgebras
import Catalogue.Properties.Support.GroupFamilies
import Catalogue.Properties.MinusTypeOrthogonalGroupsOverFiniteFields

/-! The properties of the group algebras `R[\mathrm{O}^-_{2n}(K)]` that the record O000775 asserts, for the orthogonal group `O^-_{2n}(K)` over a field `K`: each is
unital and associative over every commutative ring, semisimple over a field in which the order of
the group is not zero, by Maschke's theorem, Frobenius over every field, and not commutative over a
nonzero commutative ring when `X^2 + X + a` has no root in `K`, since the group is then not abelian.
The
group algebra is Mathlib's `MonoidAlgebra R G` of the group of record O000736, which is the
relationship `algebra-of` (`algebraOf`). -/

namespace Catalogue.MinusTypeOrthogonalGroupAlgebrasOverFiniteFields

open Catalogue.Properties Catalogue.Properties.GroupFamilies GroupAndRepresentationAlgebras

variable (n : ℕ) (K : Type) [Field K] (a : K)

/-- Let `R` be a commutative ring. Then the algebra `R[\mathrm{O}^-_{2n}(K)]` of record O000775 is, as an `R`-algebra,
the group algebra of the group `\mathrm{O}^-_{2n}(K)` of record O000736. -/
theorem algebraOf (R : Type*) [CommRing R] :
    Nonempty (MinusTypeOrthogonalGroupAlgebrasOverFiniteFields n K a R ≃ₐ[R] MonoidAlgebra R (MinusTypeOrthogonalGroupsOverFiniteFields n K a)) :=
  ⟨AlgEquiv.refl⟩

/-- Let `R` be a commutative ring. Then the group algebra `R[\mathrm{O}^-_{2n}(K)]` is unital, with identity
`e_1`. -/
theorem isUnital (R : Type*) [CommRing R] : Properties.IsUnital (MinusTypeOrthogonalGroupAlgebrasOverFiniteFields n K a R) :=
  monoidAlgebra_isUnital R _

/-- Let `R` be a commutative ring. Then the group algebra `R[\mathrm{O}^-_{2n}(K)]` is associative. -/
theorem isAssociative (R : Type*) [CommRing R] : IsAssociative (MinusTypeOrthogonalGroupAlgebrasOverFiniteFields n K a R) :=
  monoidAlgebra_isAssociative R _

/-- Let `K` be a finite field, and let `F` be a field in which the order of the group `\mathrm{O}^-_{2n}(K)` is not zero. Then the
group algebra `F[\mathrm{O}^-_{2n}(K)]` is semisimple, by Maschke's theorem. -/
theorem isSemisimple [Finite K] (F : Type*) [Field F] (h : (Nat.card (MinusTypeOrthogonalGroupsOverFiniteFields n K a) : F) ≠ 0) :
    IsSemisimple (MinusTypeOrthogonalGroupAlgebrasOverFiniteFields n K a F) := by
  have : Fintype (MinusTypeOrthogonalGroupsOverFiniteFields n K a) := Fintype.ofFinite _
  exact monoidAlgebra_isSemisimple F _ (by rwa [Nat.card_eq_fintype_card] at h)

/-- Let `K` be a finite field, and let `F` be a field. Then the group algebra `F[\mathrm{O}^-_{2n}(K)]` is Frobenius, with the linear
form taking the coefficient of `e_1`. -/
theorem isFrobenius [Finite K] (F : Type*) [Field F] : IsFrobenius F (MinusTypeOrthogonalGroupAlgebrasOverFiniteFields n K a F) :=
  monoidAlgebra_isFrobenius F _

/-- Let `K` be a field in which `X^2 + X + a` has no root, and let `R` be a nonzero commutative ring.
Then the group algebra `R[O^-_{2n}(K)]` is not commutative, since the group `O^-_{2n}(K)` is not
abelian. -/
theorem not_isCommutative (ha : ∀ x : K, x ^ 2 + x + a ≠ 0) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsCommutative (MinusTypeOrthogonalGroupAlgebrasOverFiniteFields n K a R) := by
  obtain ⟨g, h, hgh⟩ : ∃ g h : MinusTypeOrthogonalGroupsOverFiniteFields n K a, g * h ≠ h * g := by
    by_contra hc
    exact MinusTypeOrthogonalGroupsOverFiniteFields.not_isCommutative n K a ha
      (isCommutative_of_comm fun g h => not_not.1 fun hgh => hc ⟨g, h, hgh⟩)
  exact monoidAlgebra_not_isCommutative R _ hgh

end Catalogue.MinusTypeOrthogonalGroupAlgebrasOverFiniteFields
