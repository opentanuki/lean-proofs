import Catalogue.SporadicSimpleGroupAlgebras
import Catalogue.Properties.Families.GroupAndRepresentationAlgebras

/-! The properties of the group algebras `R[G] = SporadicSimpleGroupAlgebras G R` of the sporadic
simple groups and the Tits group `G` that the record O000562 asserts, over a commutative ring `R`.

* For every `G`, `R[G]` is unital (`isUnital`) and associative (`isAssociative`), and over a field
  `F` in which the order `Nat.card G` is not zero, `F[G]` is semisimple (`isSemisimple`); for an
  infinite group the hypothesis fails, since `Nat.card` is then zero.
* Over a field, `F[G]` is Frobenius for every `G` that Lean knows to be finite (`isFrobenius`),
  which covers the groups defined by generators but not the Monster and the Baby Monster. -/

namespace Catalogue.SporadicSimpleGroupAlgebras

open Catalogue.Properties GroupAndRepresentationAlgebras

/-- Let `R` be a commutative ring and `G` a sporadic simple group or the Tits group. Then `R[G]`
is unital. -/
theorem isUnital (G : Name) (R : Type*) [CommRing R] :
    Properties.IsUnital (SporadicSimpleGroupAlgebras G R) :=
  monoidAlgebra_isUnital R _

/-- Let `R` be a commutative ring and `G` a sporadic simple group or the Tits group. Then `R[G]`
is associative. -/
theorem isAssociative (G : Name) (R : Type*) [CommRing R] :
    IsAssociative (SporadicSimpleGroupAlgebras G R) :=
  monoidAlgebra_isAssociative R _

/-- Let `F` be a field and `G` a sporadic simple group or the Tits group whose order is not zero
in `F`. Then `F[G]` is semisimple. -/
theorem isSemisimple (G : Name) (F : Type*) [Field F] (h : (Nat.card (group G) : F) ≠ 0) :
    IsSemisimple (SporadicSimpleGroupAlgebras G F) := by
  by_cases hf : Finite (group G)
  · have := Fintype.ofFinite (group G)
    exact monoidAlgebra_isSemisimple F _ (by rwa [← Nat.card_eq_fintype_card])
  · have : Infinite (group G) := not_finite_iff_infinite.mp hf
    exact absurd (by rw [Nat.card_eq_zero_of_infinite, Nat.cast_zero]) h

/-- Let `F` be a field and `G` a sporadic simple group or the Tits group that is finite. Then
`F[G]` is Frobenius. -/
theorem isFrobenius (G : Name) [Finite (group G)] (F : Type*) [Field F] :
    IsFrobenius F (SporadicSimpleGroupAlgebras G F) :=
  monoidAlgebra_isFrobenius F _

end Catalogue.SporadicSimpleGroupAlgebras
