import Catalogue.SteinbergTrialityGroupAlgebras
import Catalogue.Properties.Families.GroupAndRepresentationAlgebras

/-! The properties that the record O000558 asserts of the group algebras `R[³D_4(q³)]`: each is unital and
associative over every commutative ring, semisimple over a field in which the order of the group is
not zero, by Maschke's theorem, and Frobenius over every field.
Each statement is the corresponding lemma of the family of group and representation algebras for
`R[G] = MonoidAlgebra R G`. -/

namespace Catalogue.SteinbergTrialityGroupAlgebras

open Properties GroupAndRepresentationAlgebras

/-- Let `R` be a commutative ring. Then the group algebra `R[³D_4(q³)]` is unital, with identity `e_1`. -/
theorem isUnital (p f : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] : Properties.IsUnital (SteinbergTrialityGroupAlgebras p f R) :=
  monoidAlgebra_isUnital R _

/-- Let `R` be a commutative ring. Then the group algebra `R[³D_4(q³)]` is associative. -/
theorem isAssociative (p f : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] : IsAssociative (SteinbergTrialityGroupAlgebras p f R) :=
  monoidAlgebra_isAssociative R _

/-- Let `F` be a field in which the order of the group `³D_4(q³)` is not zero. Then the group algebra
`F[³D_4(q³)]` is semisimple, by Maschke's theorem. -/
theorem isSemisimple (p f : ℕ) [Fact p.Prime] (F : Type*) [Field F] (h : (Nat.card (SteinbergTrialityGroups p f) : F) ≠ 0) :
    IsSemisimple (SteinbergTrialityGroupAlgebras p f F) := by
  have : Fintype (SteinbergTrialityGroups p f) := Fintype.ofFinite _
  exact monoidAlgebra_isSemisimple F _ (by rwa [Nat.card_eq_fintype_card] at h)

/-- Let `F` be a field. Then the group algebra `F[³D_4(q³)]` is Frobenius, with the linear form taking
the coefficient of `e_1`. -/
theorem isFrobenius (p f : ℕ) [Fact p.Prime] (F : Type*) [Field F] : IsFrobenius F (SteinbergTrialityGroupAlgebras p f F) :=
  monoidAlgebra_isFrobenius F _

end Catalogue.SteinbergTrialityGroupAlgebras
