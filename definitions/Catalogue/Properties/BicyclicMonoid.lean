import Catalogue.BicyclicMonoid
import Catalogue.Properties.Support.MagmasSemigroupsQuandles

/-! The properties of the bicyclic monoid `𝓑` that the record O000639 asserts.

* `𝓑` is associative (`isAssociative`): both bracketings of a product of three normal forms have
  the same exponents, an identity of natural numbers with `max` that `omega` decides.
* `𝓑` is unital with identity `q^0p^0` (`isUnital`), and not commutative (`not_isCommutative`):
  `pq = 1` while `qp = q^1p^1`.
* `𝓑` is infinite (`not_finite`): the powers `q^a` are distinct normal forms. -/

namespace Catalogue.BicyclicMonoid

open Properties

/-- The bicyclic monoid `𝓑` is associative. -/
theorem isAssociative : IsAssociative BicyclicMonoid := by
  refine isAssociative_iff.2 fun x y z => ?_
  simp only [mul_def, BicyclicMonoid.mk.injEq]
  omega

/-- The bicyclic monoid `𝓑` is unital: `q^0p^0` is the identity. -/
theorem isUnital : Properties.IsUnital BicyclicMonoid :=
  isUnital_of_one 1 fun x => by
    refine ⟨?_, ?_⟩ <;>
    · simp only [mul_def, show (1 : BicyclicMonoid) = ⟨0, 0⟩ from rfl]
      ext <;> dsimp only <;> omega

/-- The bicyclic monoid `𝓑` is not commutative: `pq = q^0p^0` and `qp = q^1p^1` are different
normal forms. -/
theorem not_isCommutative : ¬ IsCommutative BicyclicMonoid :=
  not_isCommutative_of (x := p) (y := q) (by decide)

/-- The bicyclic monoid `𝓑` is infinite: the powers `q^a` are distinct normal forms. -/
theorem not_finite : ¬ Finite BicyclicMonoid := by
  rw [not_finite_iff_infinite]
  exact Infinite.of_injective (fun a => (⟨a, 0⟩ : BicyclicMonoid)) fun m n h => by
    simpa using congrArg BicyclicMonoid.a h

end Catalogue.BicyclicMonoid
