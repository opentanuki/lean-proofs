import Catalogue.MetacyclicGroupAlgebras
import Catalogue.Properties.Families.GroupAndRepresentationAlgebras
import Catalogue.Properties.Support.GroupFamilies
import Catalogue.Properties.MetacyclicGroups

/-! The properties of the group algebras `R[G]` that the record O000762 asserts, for the metacyclic group `G ≔ ⟨a, b | a^m = 1, b^n = a^t, bab^{-1} = a^r⟩` with `m, n ≥ 1`, `r^n ≡ 1`, and `t(r - 1) ≡ 0 (mod m)`: each is
unital and associative over every commutative ring, semisimple over a field in which the order of
the group is not zero, by Maschke's theorem, and Frobenius over every field. The
group algebra is Mathlib's `MonoidAlgebra R G` of the group of record O000714, which is the
relationship `algebra-of` (`algebraOf`). -/

namespace Catalogue.MetacyclicGroupAlgebras

open Catalogue.Properties Catalogue.Properties.GroupFamilies GroupAndRepresentationAlgebras

variable (m n r t : ℕ) [NeZero m] [NeZero n] [Fact ((r : ZMod m) ^ n = 1)] [Fact ((t : ZMod m) * r = t)]

/-- Let `R` be a commutative ring. Then the algebra `R[G]` of record O000762 is, as an `R`-algebra,
the group algebra of the group `G` of record O000714. -/
theorem algebraOf (R : Type*) [CommRing R] :
    Nonempty (MetacyclicGroupAlgebras m n r t R ≃ₐ[R] MonoidAlgebra R (MetacyclicGroups m n r t)) :=
  ⟨AlgEquiv.refl⟩

/-- Let `R` be a commutative ring. Then the group algebra `R[G]` is unital, with identity
`e_1`. -/
theorem isUnital (R : Type*) [CommRing R] : Properties.IsUnital (MetacyclicGroupAlgebras m n r t R) :=
  monoidAlgebra_isUnital R _

/-- Let `R` be a commutative ring. Then the group algebra `R[G]` is associative. -/
theorem isAssociative (R : Type*) [CommRing R] : IsAssociative (MetacyclicGroupAlgebras m n r t R) :=
  monoidAlgebra_isAssociative R _

/-- Let `m, n ≥ 1`, `r^n ≡ 1`, and `t(r - 1) ≡ 0 (mod m)`, and let `F` be a field in which the order of the group `G` is not zero. Then the
group algebra `F[G]` is semisimple, by Maschke's theorem. -/
theorem isSemisimple (F : Type*) [Field F] (h : (Nat.card (MetacyclicGroups m n r t) : F) ≠ 0) :
    IsSemisimple (MetacyclicGroupAlgebras m n r t F) := by
  have : Fintype (MetacyclicGroups m n r t) := Fintype.ofFinite _
  exact monoidAlgebra_isSemisimple F _ (by rwa [Nat.card_eq_fintype_card] at h)

/-- Let `m, n ≥ 1`, `r^n ≡ 1`, and `t(r - 1) ≡ 0 (mod m)`, and let `F` be a field. Then the group algebra `F[G]` is Frobenius, with the linear
form taking the coefficient of `e_1`. -/
theorem isFrobenius (F : Type*) [Field F] : IsFrobenius F (MetacyclicGroupAlgebras m n r t F) :=
  monoidAlgebra_isFrobenius F _

/-- Let `r ≡ 1 (mod m)` and let `R` be a commutative ring. Then the group algebra `R[G]` of the
metacyclic group is commutative. -/
theorem isCommutative (hr : (r : ZMod m) = 1) (R : Type*) [CommRing R] :
    IsCommutative (MetacyclicGroupAlgebras m n r t R) :=
  monoidAlgebra_isCommutative R _ (IsCommutative.comm (MetacyclicGroups.isCommutative m n r t hr))

end Catalogue.MetacyclicGroupAlgebras
