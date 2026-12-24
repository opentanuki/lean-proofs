import Catalogue.ProjectiveSpecialUnitaryGroupAlgebras
import Catalogue.Properties.Families.GroupAndRepresentationAlgebras

/-! The properties that the record O000555 asserts of the group algebras `R[²A_n(q²)]`: each is unital and
associative over every commutative ring, semisimple over a field in which the order of the group is
not zero, by Maschke's theorem, and Frobenius over every field.
Each statement is the corresponding lemma of the family of group and representation algebras for
`R[G] = MonoidAlgebra R G`. -/

namespace Catalogue.ProjectiveSpecialUnitaryGroupAlgebras

open Properties GroupAndRepresentationAlgebras

/-- Let `R` be a commutative ring. Then the group algebra `R[²A_n(q²)]` is unital, with identity `e_1`. -/
theorem isUnital (n p f : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] : Properties.IsUnital (ProjectiveSpecialUnitaryGroupAlgebras n p f R) :=
  monoidAlgebra_isUnital R _

/-- Let `R` be a commutative ring. Then the group algebra `R[²A_n(q²)]` is associative. -/
theorem isAssociative (n p f : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] : IsAssociative (ProjectiveSpecialUnitaryGroupAlgebras n p f R) :=
  monoidAlgebra_isAssociative R _

/-- Let `F` be a field in which the order of the group `²A_n(q²)` is not zero. Then the group algebra
`F[²A_n(q²)]` is semisimple, by Maschke's theorem. -/
theorem isSemisimple (n p f : ℕ) [Fact p.Prime] (F : Type*) [Field F] (h : (Nat.card (ProjectiveSpecialUnitaryGroups n p f) : F) ≠ 0) :
    IsSemisimple (ProjectiveSpecialUnitaryGroupAlgebras n p f F) := by
  have : Fintype (ProjectiveSpecialUnitaryGroups n p f) := Fintype.ofFinite _
  exact monoidAlgebra_isSemisimple F _ (by rwa [Nat.card_eq_fintype_card] at h)

/-- Let `F` be a field. Then the group algebra `F[²A_n(q²)]` is Frobenius, with the linear form taking
the coefficient of `e_1`. -/
theorem isFrobenius (n p f : ℕ) [Fact p.Prime] (F : Type*) [Field F] : IsFrobenius F (ProjectiveSpecialUnitaryGroupAlgebras n p f F) :=
  monoidAlgebra_isFrobenius F _

end Catalogue.ProjectiveSpecialUnitaryGroupAlgebras
