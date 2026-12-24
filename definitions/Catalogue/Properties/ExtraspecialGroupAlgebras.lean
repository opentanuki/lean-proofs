import Catalogue.ExtraspecialGroupAlgebras
import Catalogue.Properties.Families.GroupAndRepresentationAlgebras
import Catalogue.Properties.Support.GroupFamilies
import Catalogue.Properties.ExtraspecialGroups

/-! The properties of the group algebras `R[p^{1+2n}_\pm]` that the record O000763 asserts, for the extraspecial group `p^{1+2n}_±`: each is
unital and associative over every commutative ring, semisimple over a field in which the order of
the group is not zero, by Maschke's theorem, and Frobenius over every field. The
group algebra is Mathlib's `MonoidAlgebra R G` of the group of record O000711, which is the
relationship `algebra-of` (`algebraOf`). -/

namespace Catalogue.ExtraspecialGroupAlgebras

open Catalogue.Properties Catalogue.Properties.GroupFamilies GroupAndRepresentationAlgebras

variable (p n : ℕ) (minus : Bool) [NeZero p]

/-- Let `R` be a commutative ring. Then the algebra `R[p^{1+2n}_\pm]` of record O000763 is, as an `R`-algebra,
the group algebra of the group `p^{1+2n}_\pm` of record O000711. -/
theorem algebraOf (R : Type*) [CommRing R] :
    Nonempty (ExtraspecialGroupAlgebras p n minus R ≃ₐ[R] MonoidAlgebra R (ExtraspecialGroups p n minus)) :=
  ⟨AlgEquiv.refl⟩

/-- Let `R` be a commutative ring. Then the group algebra `R[p^{1+2n}_\pm]` is unital, with identity
`e_1`. -/
theorem isUnital (R : Type*) [CommRing R] : Properties.IsUnital (ExtraspecialGroupAlgebras p n minus R) :=
  monoidAlgebra_isUnital R _

/-- Let `R` be a commutative ring. Then the group algebra `R[p^{1+2n}_\pm]` is associative. -/
theorem isAssociative (R : Type*) [CommRing R] : IsAssociative (ExtraspecialGroupAlgebras p n minus R) :=
  monoidAlgebra_isAssociative R _

/-- Let `p ≥ 1`, and let `F` be a field in which the order of the group `p^{1+2n}_\pm` is not zero. Then the
group algebra `F[p^{1+2n}_\pm]` is semisimple, by Maschke's theorem. -/
theorem isSemisimple (F : Type*) [Field F] (h : (Nat.card (ExtraspecialGroups p n minus) : F) ≠ 0) :
    IsSemisimple (ExtraspecialGroupAlgebras p n minus F) := by
  have : Fintype (ExtraspecialGroups p n minus) := Fintype.ofFinite _
  exact monoidAlgebra_isSemisimple F _ (by rwa [Nat.card_eq_fintype_card] at h)

/-- Let `p ≥ 1`, and let `F` be a field. Then the group algebra `F[p^{1+2n}_\pm]` is Frobenius, with the linear
form taking the coefficient of `e_1`. -/
theorem isFrobenius (F : Type*) [Field F] : IsFrobenius F (ExtraspecialGroupAlgebras p n minus F) :=
  monoidAlgebra_isFrobenius F _

/-- Let `p` be a prime, `n ≥ 1`, and `R` a nonzero commutative ring. Then the group algebra
`R[p^{1+2n}_±]` is not commutative. -/
theorem not_isCommutative [Fact p.Prime] (hn : 1 ≤ n) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsCommutative (ExtraspecialGroupAlgebras p n minus R) :=
  monoidAlgebra_not_isCommutative R _ (ExtraspecialGroups.mul_ne p n minus hn)

end Catalogue.ExtraspecialGroupAlgebras
