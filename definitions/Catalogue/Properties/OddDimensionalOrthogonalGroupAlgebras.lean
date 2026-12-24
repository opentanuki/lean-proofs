import Catalogue.OddDimensionalOrthogonalGroupAlgebras
import Catalogue.Properties.Families.GroupAndRepresentationAlgebras

/-! The properties that the record O000547 asserts of the group algebras `R[B_n(q)]`: each is unital and
associative over every commutative ring, semisimple over a field in which the order of the group is
not zero, by Maschke's theorem, and Frobenius over every field. The group is finite because the field `K` of its matrices is finite, which the last two statements assume.
Each statement is the corresponding lemma of the family of group and representation algebras for
`R[G] = MonoidAlgebra R G`. -/

namespace Catalogue.OddDimensionalOrthogonalGroupAlgebras

open Properties GroupAndRepresentationAlgebras

/-- Let `R` be a commutative ring. Then the group algebra `R[B_n(q)]` is unital, with identity `e_1`. -/
theorem isUnital (n : ℕ) (K : Type*) [Field K] (R : Type*) [CommRing R] : Properties.IsUnital (OddDimensionalOrthogonalGroupAlgebras n K R) :=
  monoidAlgebra_isUnital R _

/-- Let `R` be a commutative ring. Then the group algebra `R[B_n(q)]` is associative. -/
theorem isAssociative (n : ℕ) (K : Type*) [Field K] (R : Type*) [CommRing R] : IsAssociative (OddDimensionalOrthogonalGroupAlgebras n K R) :=
  monoidAlgebra_isAssociative R _

/-- Let `K` be a finite field, such as the field `𝔽_q` of the record, and let `F` be a field in which the order of the group `B_n(q)` is not zero. Then the group algebra
`F[B_n(q)]` is semisimple, by Maschke's theorem. -/
theorem isSemisimple (n : ℕ) (K : Type*) [Field K] [Finite K] (F : Type*) [Field F] (h : (Nat.card (OddDimensionalOrthogonalGroups n K) : F) ≠ 0) :
    IsSemisimple (OddDimensionalOrthogonalGroupAlgebras n K F) := by
  have : Fintype (OddDimensionalOrthogonalGroups n K) := Fintype.ofFinite _
  exact monoidAlgebra_isSemisimple F _ (by rwa [Nat.card_eq_fintype_card] at h)

/-- Let `K` be a finite field, such as the field `𝔽_q` of the record, and let `F` be a field. Then the group algebra `F[B_n(q)]` is Frobenius, with the linear form taking
the coefficient of `e_1`. -/
theorem isFrobenius (n : ℕ) (K : Type*) [Field K] [Finite K] (F : Type*) [Field F] : IsFrobenius F (OddDimensionalOrthogonalGroupAlgebras n K F) :=
  monoidAlgebra_isFrobenius F _

end Catalogue.OddDimensionalOrthogonalGroupAlgebras
