import Catalogue.SmallReeGroupAlgebras
import Catalogue.Properties.Families.GroupAndRepresentationAlgebras

/-! The properties that the record O000560 asserts of the group algebras `R[²G_2(q)]`: each is unital and
associative over every commutative ring, semisimple over a field in which the order of the group is
not zero, by Maschke's theorem, and Frobenius over every field.
Each statement is the corresponding lemma of the family of group and representation algebras for
`R[G] = MonoidAlgebra R G`. -/

namespace Catalogue.SmallReeGroupAlgebras

open Properties GroupAndRepresentationAlgebras

/-- Let `R` be a commutative ring. Then the group algebra `R[²G_2(q)]` is unital, with identity `e_1`. -/
theorem isUnital (n : ℕ) (R : Type*) [CommRing R] : Properties.IsUnital (SmallReeGroupAlgebras n R) :=
  monoidAlgebra_isUnital R _

/-- Let `R` be a commutative ring. Then the group algebra `R[²G_2(q)]` is associative. -/
theorem isAssociative (n : ℕ) (R : Type*) [CommRing R] : IsAssociative (SmallReeGroupAlgebras n R) :=
  monoidAlgebra_isAssociative R _

/-- Let `F` be a field in which the order of the group `²G_2(q)` is not zero. Then the group algebra
`F[²G_2(q)]` is semisimple, by Maschke's theorem. -/
theorem isSemisimple (n : ℕ) (F : Type*) [Field F] (h : (Nat.card (SmallReeGroups n) : F) ≠ 0) :
    IsSemisimple (SmallReeGroupAlgebras n F) := by
  have : Fintype (SmallReeGroups n) := Fintype.ofFinite _
  exact monoidAlgebra_isSemisimple F _ (by rwa [Nat.card_eq_fintype_card] at h)

/-- Let `F` be a field. Then the group algebra `F[²G_2(q)]` is Frobenius, with the linear form taking
the coefficient of `e_1`. -/
theorem isFrobenius (n : ℕ) (F : Type*) [Field F] : IsFrobenius F (SmallReeGroupAlgebras n F) :=
  monoidAlgebra_isFrobenius F _

end Catalogue.SmallReeGroupAlgebras
