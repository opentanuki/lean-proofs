import Catalogue.ComplexReflectionGroupAlgebras
import Catalogue.Properties.Families.GroupAndRepresentationAlgebras
import Catalogue.Properties.Support.GroupFamilies
import Catalogue.Properties.ComplexReflectionGroups

/-! The properties of the group algebras `R[G(m, p, n)]` that the record O000766 asserts, for the complex reflection group `G(m, p, n)` with `p ∣ m`: each is
unital and associative over every commutative ring, semisimple over a field in which the order of
the group is not zero, by Maschke's theorem, and Frobenius over every field. The
group algebra is Mathlib's `MonoidAlgebra R G` of the group of record O000728, which is the
relationship `algebra-of` (`algebraOf`). -/

namespace Catalogue.ComplexReflectionGroupAlgebras

open Catalogue.Properties Catalogue.Properties.GroupFamilies GroupAndRepresentationAlgebras

variable (m p n : ℕ) [NeZero m] [Fact (p ∣ m)]

/-- Let `R` be a commutative ring. Then the algebra `R[G(m, p, n)]` of record O000766 is, as an `R`-algebra,
the group algebra of the group `G(m, p, n)` of record O000728. -/
theorem algebraOf (R : Type*) [CommRing R] :
    Nonempty (ComplexReflectionGroupAlgebras m p n R ≃ₐ[R] MonoidAlgebra R (ComplexReflectionGroups m p n)) :=
  ⟨AlgEquiv.refl⟩

/-- Let `R` be a commutative ring. Then the group algebra `R[G(m, p, n)]` is unital, with identity
`e_1`. -/
theorem isUnital (R : Type*) [CommRing R] : Properties.IsUnital (ComplexReflectionGroupAlgebras m p n R) :=
  monoidAlgebra_isUnital R _

/-- Let `R` be a commutative ring. Then the group algebra `R[G(m, p, n)]` is associative. -/
theorem isAssociative (R : Type*) [CommRing R] : IsAssociative (ComplexReflectionGroupAlgebras m p n R) :=
  monoidAlgebra_isAssociative R _

/-- Let `m ≥ 1` and `p ∣ m`, and let `F` be a field in which the order of the group `G(m, p, n)` is not zero. Then the
group algebra `F[G(m, p, n)]` is semisimple, by Maschke's theorem. -/
theorem isSemisimple (F : Type*) [Field F] (h : (Nat.card (ComplexReflectionGroups m p n) : F) ≠ 0) :
    IsSemisimple (ComplexReflectionGroupAlgebras m p n F) := by
  have : Fintype (ComplexReflectionGroups m p n) := Fintype.ofFinite _
  exact monoidAlgebra_isSemisimple F _ (by rwa [Nat.card_eq_fintype_card] at h)

/-- Let `m ≥ 1` and `p ∣ m`, and let `F` be a field. Then the group algebra `F[G(m, p, n)]` is Frobenius, with the linear
form taking the coefficient of `e_1`. -/
theorem isFrobenius (F : Type*) [Field F] : IsFrobenius F (ComplexReflectionGroupAlgebras m p n F) :=
  monoidAlgebra_isFrobenius F _

/-- Let `p ∣ m` and let `R` be a commutative ring. Then the group algebra `R[G(m, p, 1)]` is
commutative. -/
theorem isCommutative_one (R : Type*) [CommRing R] :
    IsCommutative (ComplexReflectionGroupAlgebras m p 1 R) :=
  monoidAlgebra_isCommutative R _ (IsCommutative.comm (ComplexReflectionGroups.isCommutative_one m p))

/-- Let `n ≥ 3`, `p ∣ m`, and let `R` be a nonzero commutative ring. Then the group algebra
`R[G(m, p, n)]` is not commutative. -/
theorem not_isCommutative (hn : 3 ≤ n) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsCommutative (ComplexReflectionGroupAlgebras m p n R) := fun h =>
  ComplexReflectionGroups.not_isCommutative m p n hn (isCommutative_of_comm fun g g' => by
    by_contra hne
    exact monoidAlgebra_not_isCommutative R _ hne h)

end Catalogue.ComplexReflectionGroupAlgebras
