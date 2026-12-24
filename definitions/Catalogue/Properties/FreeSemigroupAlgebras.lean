import Catalogue.FreeSemigroupAlgebras
import Catalogue.Properties.FreeSemigroups

/-! The properties of the free semigroup algebras `R⟨X_k⟩₊` that the record O000636 asserts.

* `R⟨X_k⟩₊` is associative (`isAssociative`), since `X_k^+` is.
* `R⟨X_k⟩₊` is commutative for `k ≤ 1` (`isCommutative`) and not commutative for `k ≥ 2` over a
  nonzero ring (`not_isCommutative`), by the transfer theorem `MagmaAlgebra.isCommutative_iff`.
* For `k ≥ 1` it is not unital over a nonzero ring (`not_isUnital`): a product `w x_1` has length
  at least two, so the coefficient of `[x_1]` in `u[x_1]` vanishes. -/

namespace Catalogue.FreeSemigroupAlgebras

open OpenTanuki Structures Properties

/-- The free semigroup algebra `R⟨X_k⟩₊` is associative, since concatenation of words is. -/
theorem isAssociative (k : ℕ) (R : Type*) [CommRing R] :
    IsAssociative (FreeSemigroupAlgebras k R) :=
  MagmaAlgebra.isAssociative R (FreeSemigroups.isAssociative k)

/-- For `k ≤ 1`, which includes the record's `k = 1`, the free semigroup algebra `R⟨X_k⟩₊` is
commutative, since the free semigroup on at most one letter is. -/
theorem isCommutative {k : ℕ} (hk : k ≤ 1) (R : Type*) [CommRing R] :
    IsCommutative (FreeSemigroupAlgebras k R) :=
  MagmaAlgebra.isCommutative R (FreeSemigroups.isCommutative hk)

/-- For `k ≥ 2` and a nonzero ring `R`, the free semigroup algebra `R⟨X_k⟩₊` is not commutative:
the basis elements `[x_1x_2]` and `[x_2x_1]` differ. -/
theorem not_isCommutative {k : ℕ} (hk : 2 ≤ k) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsCommutative (FreeSemigroupAlgebras k R) := fun h =>
  FreeSemigroups.not_isCommutative hk ((MagmaAlgebra.isCommutative_iff R).1 h)

/-- For `k ≥ 1` and a nonzero ring `R`, the free semigroup algebra `R⟨X_k⟩₊` is not unital: for
every `u`, the coefficient of `[x_1]` in `u[x_1]` is `0`, since a product `w x_1` has length at
least two. -/
theorem not_isUnital {k : ℕ} (hk : 0 < k) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ Properties.IsUnital (FreeSemigroupAlgebras k R) := by
  rintro ⟨u, hu⟩
  have h := congrArg (fun v : FreeSemigroupAlgebras k R => v.coeff (FreeSemigroup.of ⟨0, hk⟩))
    (hu (MonoidAlgebra.single (FreeSemigroup.of ⟨0, hk⟩) 1)).1
  rw [MonoidAlgebra.coeff_mul_single_of_forall_mul_ne] at h
  · simp at h
  · intro a ha
    have := congrArg FreeSemigroup.length ha
    rw [FreeSemigroup.length_mul] at this
    have : 0 < a.length := Nat.succ_pos _
    omega

end Catalogue.FreeSemigroupAlgebras
