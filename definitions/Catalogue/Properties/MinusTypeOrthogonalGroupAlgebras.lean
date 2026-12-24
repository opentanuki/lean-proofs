import Catalogue.MinusTypeOrthogonalGroupAlgebras
import Catalogue.Properties.Families.GroupAndRepresentationAlgebras

/-! The properties that the record O000556 asserts of the group algebras `R[²D_n(q²)]`: each is unital and
associative over every commutative ring, semisimple over a field in which the order of the group is
not zero, by Maschke's theorem, and Frobenius over every field. The group is finite because the field `K` of its matrices is finite, which the last two statements assume.
Each statement is the corresponding lemma of the family of group and representation algebras for
`R[G] = MonoidAlgebra R G`. -/

namespace Catalogue.MinusTypeOrthogonalGroupAlgebras

open Properties GroupAndRepresentationAlgebras

/-- Let `R` be a commutative ring. Then the group algebra `R[²D_n(q²)]` is unital, with identity `e_1`. -/
theorem isUnital (n : ℕ) (K : Type*) [Field K] (a : K) (R : Type*) [CommRing R] : Properties.IsUnital (MinusTypeOrthogonalGroupAlgebras n K a R) :=
  monoidAlgebra_isUnital R _

/-- Let `R` be a commutative ring. Then the group algebra `R[²D_n(q²)]` is associative. -/
theorem isAssociative (n : ℕ) (K : Type*) [Field K] (a : K) (R : Type*) [CommRing R] : IsAssociative (MinusTypeOrthogonalGroupAlgebras n K a R) :=
  monoidAlgebra_isAssociative R _

/-- Let `K` be a finite field, such as the field `𝔽_q` of the record, and let `F` be a field in which the order of the group `²D_n(q²)` is not zero. Then the group algebra
`F[²D_n(q²)]` is semisimple, by Maschke's theorem. -/
theorem isSemisimple (n : ℕ) (K : Type*) [Field K] (a : K) [Finite K] (F : Type*) [Field F] (h : (Nat.card (MinusTypeOrthogonalGroups n K a) : F) ≠ 0) :
    IsSemisimple (MinusTypeOrthogonalGroupAlgebras n K a F) := by
  have : Fintype (MinusTypeOrthogonalGroups n K a) := Fintype.ofFinite _
  exact monoidAlgebra_isSemisimple F _ (by rwa [Nat.card_eq_fintype_card] at h)

/-- Let `K` be a finite field, such as the field `𝔽_q` of the record, and let `F` be a field. Then the group algebra `F[²D_n(q²)]` is Frobenius, with the linear form taking
the coefficient of `e_1`. -/
theorem isFrobenius (n : ℕ) (K : Type*) [Field K] (a : K) [Finite K] (F : Type*) [Field F] : IsFrobenius F (MinusTypeOrthogonalGroupAlgebras n K a F) :=
  monoidAlgebra_isFrobenius F _

end Catalogue.MinusTypeOrthogonalGroupAlgebras
