import Catalogue.SteinbergGroupAlgebras2E6
import Catalogue.Properties.Families.GroupAndRepresentationAlgebras

/-! The properties that the record O000557 asserts of the group algebras `R[²E_6(q²)]`: each is unital and
associative over every commutative ring, semisimple over a field in which the order of the group is
not zero, by Maschke's theorem, and Frobenius over every field.
Each statement is the corresponding lemma of the family of group and representation algebras for
`R[G] = MonoidAlgebra R G`. -/

namespace Catalogue.SteinbergGroupAlgebras2E6

open Properties GroupAndRepresentationAlgebras

/-- Let `R` be a commutative ring. Then the group algebra `R[²E_6(q²)]` is unital, with identity `e_1`. -/
theorem isUnital (p f : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] : Properties.IsUnital (SteinbergGroupAlgebras2E6 p f R) :=
  monoidAlgebra_isUnital R _

/-- Let `R` be a commutative ring. Then the group algebra `R[²E_6(q²)]` is associative. -/
theorem isAssociative (p f : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] : IsAssociative (SteinbergGroupAlgebras2E6 p f R) :=
  monoidAlgebra_isAssociative R _

/-- Let `F` be a field in which the order of the group `²E_6(q²)` is not zero. Then the group algebra
`F[²E_6(q²)]` is semisimple, by Maschke's theorem. -/
theorem isSemisimple (p f : ℕ) [Fact p.Prime] (F : Type*) [Field F] (h : (Nat.card (SteinbergGroups2E6 p f) : F) ≠ 0) :
    IsSemisimple (SteinbergGroupAlgebras2E6 p f F) := by
  have : Fintype (SteinbergGroups2E6 p f) := Fintype.ofFinite _
  exact monoidAlgebra_isSemisimple F _ (by rwa [Nat.card_eq_fintype_card] at h)

/-- Let `F` be a field. Then the group algebra `F[²E_6(q²)]` is Frobenius, with the linear form taking
the coefficient of `e_1`. -/
theorem isFrobenius (p f : ℕ) [Fact p.Prime] (F : Type*) [Field F] : IsFrobenius F (SteinbergGroupAlgebras2E6 p f F) :=
  monoidAlgebra_isFrobenius F _

end Catalogue.SteinbergGroupAlgebras2E6
