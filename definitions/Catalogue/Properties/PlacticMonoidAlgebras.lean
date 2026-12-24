import Catalogue.PlacticMonoidAlgebras
import Catalogue.Properties.PlacticMonoids

/-! The properties of the plactic monoid algebras `R[Pl_k]` that the record O000638 asserts.

* `R[Pl_k]` is unital and associative (`isUnital`, `isAssociative`), being Mathlib's monoid
  algebra of a monoid.
* `R[Pl_k]` is commutative for `k ≤ 1` (`isCommutative`) and not commutative for `k ≥ 2` over a
  nonzero ring (`not_isCommutative`), by the transfer theorem `MagmaAlgebra.isCommutative_iff`. -/

namespace Catalogue.PlacticMonoidAlgebras

open OpenTanuki Structures Properties

/-- The plactic monoid algebra `R[Pl_k]` is unital: the basis element of the empty tableau is the
identity. -/
theorem isUnital (k : ℕ) (R : Type*) [CommRing R] :
    Properties.IsUnital (PlacticMonoidAlgebras k R) :=
  isUnital_of_one 1 fun x => ⟨one_mul x, mul_one x⟩

/-- The plactic monoid algebra `R[Pl_k]` is associative. -/
theorem isAssociative (k : ℕ) (R : Type*) [CommRing R] :
    IsAssociative (PlacticMonoidAlgebras k R) :=
  isAssociative_iff.2 mul_assoc

/-- For `k ≤ 1`, which includes the record's `k = 1`, the plactic monoid algebra `R[Pl_k]` is
commutative, since the plactic monoid on at most one letter is. -/
theorem isCommutative {k : ℕ} (hk : k ≤ 1) (R : Type*) [CommRing R] :
    IsCommutative (PlacticMonoidAlgebras k R) :=
  MagmaAlgebra.isCommutative R (PlacticMonoids.isCommutative hk)

/-- For `k ≥ 2` and a nonzero ring `R`, the plactic monoid algebra `R[Pl_k]` is not commutative:
the products of the one-box tableaux `1` and `2` in the two orders differ. -/
theorem not_isCommutative {k : ℕ} (hk : 2 ≤ k) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsCommutative (PlacticMonoidAlgebras k R) := fun h =>
  PlacticMonoids.not_isCommutative hk ((MagmaAlgebra.isCommutative_iff R).1 h)

end Catalogue.PlacticMonoidAlgebras
