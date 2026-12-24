import Catalogue.ChevalleyGroupAlgebrasF4
import Catalogue.Properties.Families.GroupAndRepresentationAlgebras

/-! The properties that the record O000553 asserts of the group algebras `R[F_4(q)]`: each is unital and
associative over every commutative ring, semisimple over a field in which the order of the group is
not zero, by Maschke's theorem, and Frobenius over every field. The group is finite because the field `K` of its matrices is finite, which the last two statements assume.
Each statement is the corresponding lemma of the family of group and representation algebras for
`R[G] = MonoidAlgebra R G`. -/

namespace Catalogue.ChevalleyGroupAlgebrasF4

open Properties GroupAndRepresentationAlgebras

/-- Let `R` be a commutative ring. Then the group algebra `R[F_4(q)]` is unital, with identity `e_1`. -/
theorem isUnital (K : Type*) [Field K] (R : Type*) [CommRing R] : Properties.IsUnital (ChevalleyGroupAlgebrasF4 K R) :=
  monoidAlgebra_isUnital R _

/-- Let `R` be a commutative ring. Then the group algebra `R[F_4(q)]` is associative. -/
theorem isAssociative (K : Type*) [Field K] (R : Type*) [CommRing R] : IsAssociative (ChevalleyGroupAlgebrasF4 K R) :=
  monoidAlgebra_isAssociative R _

/-- Let `K` be a finite field, such as the field `𝔽_q` of the record, and let `F` be a field in which the order of the group `F_4(q)` is not zero. Then the group algebra
`F[F_4(q)]` is semisimple, by Maschke's theorem. -/
theorem isSemisimple (K : Type*) [Field K] [Finite K] (F : Type*) [Field F] (h : (Nat.card (ChevalleyGroupsF4 K) : F) ≠ 0) :
    IsSemisimple (ChevalleyGroupAlgebrasF4 K F) := by
  have : Fintype (ChevalleyGroupsF4 K) := Fintype.ofFinite _
  exact monoidAlgebra_isSemisimple F _ (by rwa [Nat.card_eq_fintype_card] at h)

/-- Let `K` be a finite field, such as the field `𝔽_q` of the record, and let `F` be a field. Then the group algebra `F[F_4(q)]` is Frobenius, with the linear form taking
the coefficient of `e_1`. -/
theorem isFrobenius (K : Type*) [Field K] [Finite K] (F : Type*) [Field F] : IsFrobenius F (ChevalleyGroupAlgebrasF4 K F) :=
  monoidAlgebra_isFrobenius F _

end Catalogue.ChevalleyGroupAlgebrasF4
