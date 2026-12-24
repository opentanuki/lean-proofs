import Catalogue.FreeMonoidAlgebras
import Catalogue.Properties.FreeMonoids

/-! The properties of the free monoid algebras `R⟨X_k⟩` that the record O000634 asserts.

* `R⟨X_k⟩` is unital and associative (`isUnital`, `isAssociative`), being Mathlib's monoid
  algebra of a monoid, with the empty word as identity.
* `R⟨X_k⟩` is commutative for `k ≤ 1` (`isCommutative`), since `X_k^*` is, and not commutative
  for `k ≥ 2` over a nonzero ring (`not_isCommutative`), by the transfer theorem
  `MagmaAlgebra.isCommutative_iff`. -/

namespace Catalogue.FreeMonoidAlgebras

open OpenTanuki Structures Properties

/-- The free monoid algebra `R⟨X_k⟩` is unital: the basis element of the empty word is the
identity. -/
theorem isUnital (k : ℕ) (R : Type*) [CommRing R] : Properties.IsUnital (FreeMonoidAlgebras k R) :=
  isUnital_of_one 1 fun x => ⟨one_mul x, mul_one x⟩

/-- The free monoid algebra `R⟨X_k⟩` is associative. -/
theorem isAssociative (k : ℕ) (R : Type*) [CommRing R] : IsAssociative (FreeMonoidAlgebras k R) :=
  isAssociative_iff.2 mul_assoc

/-- For `k ≤ 1`, which includes the record's `k = 1`, the free monoid algebra `R⟨X_k⟩` is
commutative, since the free monoid on at most one letter is. -/
theorem isCommutative {k : ℕ} (hk : k ≤ 1) (R : Type*) [CommRing R] :
    IsCommutative (FreeMonoidAlgebras k R) :=
  MagmaAlgebra.isCommutative R (FreeMonoids.isCommutative hk)

/-- For `k ≥ 2` and a nonzero ring `R`, the free monoid algebra `R⟨X_k⟩` is not commutative: the
basis elements `[x_1x_2]` and `[x_2x_1]` differ. -/
theorem not_isCommutative {k : ℕ} (hk : 2 ≤ k) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsCommutative (FreeMonoidAlgebras k R) := fun h =>
  FreeMonoids.not_isCommutative hk ((MagmaAlgebra.isCommutative_iff R).1 h)

end Catalogue.FreeMonoidAlgebras
