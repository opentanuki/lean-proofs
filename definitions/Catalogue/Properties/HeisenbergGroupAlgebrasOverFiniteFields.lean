import Catalogue.HeisenbergGroupAlgebrasOverFiniteFields
import Catalogue.Properties.Families.GroupAndRepresentationAlgebras
import Catalogue.Properties.Support.GroupFamilies
import Catalogue.Properties.HeisenbergGroupsOverFiniteFields

/-! The properties of the group algebras `R[H_{2n+1}(K)]` that the record O000764 asserts, for the Heisenberg group `H_{2n+1}(K)` over a field `K`: each is
unital and associative over every commutative ring, semisimple over a field in which the order of
the group is not zero, by Maschke's theorem, and Frobenius over every field. The
group algebra is Mathlib's `MonoidAlgebra R G` of the group of record O000712, which is the
relationship `algebra-of` (`algebraOf`). -/

namespace Catalogue.HeisenbergGroupAlgebrasOverFiniteFields

open Catalogue.Properties Catalogue.Properties.GroupFamilies GroupAndRepresentationAlgebras

variable (n : ℕ) (K : Type) [Field K]

/-- Let `R` be a commutative ring. Then the algebra `R[H_{2n+1}(K)]` of record O000764 is, as an `R`-algebra,
the group algebra of the group `H_{2n+1}(K)` of record O000712. -/
theorem algebraOf (R : Type*) [CommRing R] :
    Nonempty (HeisenbergGroupAlgebrasOverFiniteFields n K R ≃ₐ[R] MonoidAlgebra R (HeisenbergGroupsOverFiniteFields n K)) :=
  ⟨AlgEquiv.refl⟩

/-- Let `R` be a commutative ring. Then the group algebra `R[H_{2n+1}(K)]` is unital, with identity
`e_1`. -/
theorem isUnital (R : Type*) [CommRing R] : Properties.IsUnital (HeisenbergGroupAlgebrasOverFiniteFields n K R) :=
  monoidAlgebra_isUnital R _

/-- Let `R` be a commutative ring. Then the group algebra `R[H_{2n+1}(K)]` is associative. -/
theorem isAssociative (R : Type*) [CommRing R] : IsAssociative (HeisenbergGroupAlgebrasOverFiniteFields n K R) :=
  monoidAlgebra_isAssociative R _

/-- Let `K` be a finite field, and let `F` be a field in which the order of the group `H_{2n+1}(K)` is not zero. Then the
group algebra `F[H_{2n+1}(K)]` is semisimple, by Maschke's theorem. -/
theorem isSemisimple [Fintype K] [DecidableEq K] (F : Type*) [Field F] (h : (Nat.card (HeisenbergGroupsOverFiniteFields n K) : F) ≠ 0) :
    IsSemisimple (HeisenbergGroupAlgebrasOverFiniteFields n K F) := by
  have : Fintype (HeisenbergGroupsOverFiniteFields n K) := Fintype.ofFinite _
  exact monoidAlgebra_isSemisimple F _ (by rwa [Nat.card_eq_fintype_card] at h)

/-- Let `K` be a finite field, and let `F` be a field. Then the group algebra `F[H_{2n+1}(K)]` is Frobenius, with the linear
form taking the coefficient of `e_1`. -/
theorem isFrobenius [Fintype K] [DecidableEq K] (F : Type*) [Field F] : IsFrobenius F (HeisenbergGroupAlgebrasOverFiniteFields n K F) :=
  monoidAlgebra_isFrobenius F _

/-- Let `n ≥ 1`, let `K` be a field, and let `R` be a nonzero commutative ring. Then the group algebra
`R[H_{2n+1}(K)]` is not commutative. -/
theorem not_isCommutative (hn : 1 ≤ n) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsCommutative (HeisenbergGroupAlgebrasOverFiniteFields n K R) :=
  monoidAlgebra_not_isCommutative R _ (HeisenbergGroupsOverFiniteFields.mul_ne n K hn)

end Catalogue.HeisenbergGroupAlgebrasOverFiniteFields
