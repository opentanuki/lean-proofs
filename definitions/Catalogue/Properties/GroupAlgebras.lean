import Catalogue.GroupAlgebras
import Catalogue.Properties.Families.GroupAndRepresentationAlgebras

/-! The properties of the group algebras `R[G]` of finite groups that the record O000124 asserts.

* `R[G]` is unital (`isUnital`) and associative (`isAssociative`) over every commutative ring, and
  commutative when `G` is abelian (`isCommutative`).
* Over a field `F` whose characteristic does not divide the order of `G`, `F[G]` is semisimple,
  which is Maschke's theorem (`isSemisimple`), and when the characteristic divides the order of `G`,
  `F[G]` is not semisimple (`not_isSemisimple`).
* Over every field `F`, `F[G]` is Frobenius (`isFrobenius`).

Each statement is the corresponding lemma of the family, for `R[G] = MonoidAlgebra R G`. -/

namespace Catalogue.GroupAlgebras

open Properties GroupAndRepresentationAlgebras

variable (G : Type*) [Group G] [Fintype G]

/-- For every finite group `G` and every commutative ring `R`, the group algebra `R[G]` is unital,
with identity `e_1`. -/
theorem isUnital (R : Type*) [CommRing R] : Properties.IsUnital (GroupAlgebras G R) :=
  monoidAlgebra_isUnital R G

/-- For every finite group `G` and every commutative ring `R`, the group algebra `R[G]` is
associative. -/
theorem isAssociative (R : Type*) [CommRing R] : IsAssociative (GroupAlgebras G R) :=
  monoidAlgebra_isAssociative R G

/-- For every finite abelian group `G` and every commutative ring `R`, the group algebra `R[G]` is
commutative. -/
theorem isCommutative (R : Type*) [CommRing R] (hG : ∀ g h : G, g * h = h * g) :
    IsCommutative (GroupAlgebras G R) :=
  monoidAlgebra_isCommutative R G hG

/-- Maschke's theorem: for every finite group `G` and every field `F` whose characteristic does not
divide the order of `G`, the group algebra `F[G]` is semisimple. -/
theorem isSemisimple (F : Type*) [Field F] (hF : ¬ringChar F ∣ Fintype.card G) :
    IsSemisimple (GroupAlgebras G F) :=
  monoidAlgebra_isSemisimple F G ((natCast_ne_zero_iff F _).2 hF)

/-- For every finite group `G` and every field `F` whose characteristic divides the order of `G`,
the group algebra `F[G]` is not semisimple. -/
theorem not_isSemisimple (F : Type*) [Field F] (hF : ringChar F ∣ Fintype.card G) :
    ¬IsSemisimple (GroupAlgebras G F) :=
  monoidAlgebra_not_isSemisimple F G ((CharP.cast_eq_zero_iff F (ringChar F) _).2 hF)

/-- For every finite group `G` and every field `F`, the group algebra `F[G]` is Frobenius, with the
linear form taking the coefficient of `e_1`. -/
theorem isFrobenius (F : Type*) [Field F] : IsFrobenius F (GroupAlgebras G F) :=
  monoidAlgebra_isFrobenius F G

end Catalogue.GroupAlgebras
