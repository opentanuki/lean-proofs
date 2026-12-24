import Catalogue.SymplecticGroupAlgebrasOverFiniteFields
import Catalogue.Properties.Families.GroupAndRepresentationAlgebras
import Catalogue.Properties.Support.GroupFamilies
import Catalogue.Properties.SymplecticGroupsOverFiniteFields

/-! The properties of the group algebras `R[\mathrm{Sp}_{2n}(K)]` that the record O000772 asserts, for the symplectic group `Sp_{2n}(K)` over a field `K`: each is
unital and associative over every commutative ring, semisimple over a field in which the order of
the group is not zero, by Maschke's theorem, and Frobenius over every field. The
group algebra is Mathlib's `MonoidAlgebra R G` of the group of record O000733, which is the
relationship `algebra-of` (`algebraOf`). -/

namespace Catalogue.SymplecticGroupAlgebrasOverFiniteFields

open Catalogue.Properties Catalogue.Properties.GroupFamilies GroupAndRepresentationAlgebras

variable (n : ℕ) (K : Type) [Field K]

/-- Let `R` be a commutative ring. Then the algebra `R[\mathrm{Sp}_{2n}(K)]` of record O000772 is, as an `R`-algebra,
the group algebra of the group `\mathrm{Sp}_{2n}(K)` of record O000733. -/
theorem algebraOf (R : Type*) [CommRing R] :
    Nonempty (SymplecticGroupAlgebrasOverFiniteFields n K R ≃ₐ[R] MonoidAlgebra R (SymplecticGroupsOverFiniteFields n K)) :=
  ⟨AlgEquiv.refl⟩

/-- Let `R` be a commutative ring. Then the group algebra `R[\mathrm{Sp}_{2n}(K)]` is unital, with identity
`e_1`. -/
theorem isUnital (R : Type*) [CommRing R] : Properties.IsUnital (SymplecticGroupAlgebrasOverFiniteFields n K R) :=
  monoidAlgebra_isUnital R _

/-- Let `R` be a commutative ring. Then the group algebra `R[\mathrm{Sp}_{2n}(K)]` is associative. -/
theorem isAssociative (R : Type*) [CommRing R] : IsAssociative (SymplecticGroupAlgebrasOverFiniteFields n K R) :=
  monoidAlgebra_isAssociative R _

/-- Let `K` be a finite field, and let `F` be a field in which the order of the group `\mathrm{Sp}_{2n}(K)` is not zero. Then the
group algebra `F[\mathrm{Sp}_{2n}(K)]` is semisimple, by Maschke's theorem. -/
theorem isSemisimple [Finite K] (F : Type*) [Field F] (h : (Nat.card (SymplecticGroupsOverFiniteFields n K) : F) ≠ 0) :
    IsSemisimple (SymplecticGroupAlgebrasOverFiniteFields n K F) := by
  have : Fintype (SymplecticGroupsOverFiniteFields n K) := Fintype.ofFinite _
  exact monoidAlgebra_isSemisimple F _ (by rwa [Nat.card_eq_fintype_card] at h)

/-- Let `K` be a finite field, and let `F` be a field. Then the group algebra `F[\mathrm{Sp}_{2n}(K)]` is Frobenius, with the linear
form taking the coefficient of `e_1`. -/
theorem isFrobenius [Finite K] (F : Type*) [Field F] : IsFrobenius F (SymplecticGroupAlgebrasOverFiniteFields n K F) :=
  monoidAlgebra_isFrobenius F _

/-- Let `n ≥ 1`, let `K` be a field, and let `R` be a nonzero commutative ring. Then the group algebra
`R[Sp_{2n}(K)]` is not commutative. -/
theorem not_isCommutative (hn : 1 ≤ n) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsCommutative (SymplecticGroupAlgebrasOverFiniteFields n K R) :=
  monoidAlgebra_not_isCommutative R _ (SymplecticGroupsOverFiniteFields.mul_ne n K hn)

end Catalogue.SymplecticGroupAlgebrasOverFiniteFields
