import Catalogue.ChevalleyGroupAlgebrasE6
import Catalogue.Properties.Families.GroupAndRepresentationAlgebras

/-! The properties that the record O000550 asserts of the group algebras `R[E_6(q)]`: each is unital and
associative over every commutative ring, semisimple over a field in which the order of the group is
not zero, by Maschke's theorem, and Frobenius over every field. The group is finite because the field `K` of its matrices is finite, which the last two statements assume.
Each statement is the corresponding lemma of the family of group and representation algebras for
`R[G] = MonoidAlgebra R G`. -/

namespace Catalogue.ChevalleyGroupAlgebrasE6

open Properties GroupAndRepresentationAlgebras

/-- Let `R` be a commutative ring. Then the group algebra `R[E_6(q)]` is unital, with identity `e_1`. -/
theorem isUnital (K : Type*) [Field K] (R : Type*) [CommRing R] : Properties.IsUnital (ChevalleyGroupAlgebrasE6 K R) :=
  monoidAlgebra_isUnital R _

/-- Let `R` be a commutative ring. Then the group algebra `R[E_6(q)]` is associative. -/
theorem isAssociative (K : Type*) [Field K] (R : Type*) [CommRing R] : IsAssociative (ChevalleyGroupAlgebrasE6 K R) :=
  monoidAlgebra_isAssociative R _

/-- Let `K` be a finite field, such as the field `𝔽_q` of the record, and let `F` be a field in which the order of the group `E_6(q)` is not zero. Then the group algebra
`F[E_6(q)]` is semisimple, by Maschke's theorem. -/
theorem isSemisimple (K : Type*) [Field K] [Finite K] (F : Type*) [Field F] (h : (Nat.card (ChevalleyGroupsE6 K) : F) ≠ 0) :
    IsSemisimple (ChevalleyGroupAlgebrasE6 K F) := by
  have : Fintype (ChevalleyGroupsE6 K) := Fintype.ofFinite _
  exact monoidAlgebra_isSemisimple F _ (by rwa [Nat.card_eq_fintype_card] at h)

/-- Let `K` be a finite field, such as the field `𝔽_q` of the record, and let `F` be a field. Then the group algebra `F[E_6(q)]` is Frobenius, with the linear form taking
the coefficient of `e_1`. -/
theorem isFrobenius (K : Type*) [Field K] [Finite K] (F : Type*) [Field F] : IsFrobenius F (ChevalleyGroupAlgebrasE6 K F) :=
  monoidAlgebra_isFrobenius F _

end Catalogue.ChevalleyGroupAlgebrasE6
