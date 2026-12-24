import Catalogue.FreeLoops
import Catalogue.Properties.Support.LoopsQuasigroups

/-! The properties of the free loops that the record O000616 asserts, for `k ≥ 1` generators.

* The homomorphism to the loop of order five with the rows `01234`, `12043`, `23401`, `34120`,
  `40312` that sends every generator to `1` (`toLoopFive`) sends `(x₁x₁)x₁` to `3` and `x₁(x₁x₁)` to
  `0`. So the free loop is not associative (`not_isAssociative`) and not commutative, since
  `(x₁x₁)x₁` and `x₁(x₁x₁)` are the products of `x₁x₁` and `x₁` in the two orders
  (`not_isCommutative`).
* The homomorphism to the multiplicative group of the integers that sends every generator to `1`
  is surjective, so the free loop is infinite (`not_finite`).
* The free loop is unital, with the class of the empty word as its identity (`isUnital`). -/

namespace Catalogue

open OpenTanuki Structures Properties

namespace FreeLoops

/-- The homomorphism from the free loop on `k` generators to the loop of order five that sends
every generator to `1`. -/
def toLoopFive (k : ℕ) : FreeLoops k →ₙ* LoopFive :=
  PresentedLoop.lift (fun _ => loopFiveGen) fun _ _ h => h.elim

/-- The homomorphism `toLoopFive` sends every generator to `1`. -/
theorem toLoopFive_gen {k : ℕ} (i : Fin k) : toLoopFive k (gen i) = loopFiveGen :=
  rfl

/-- For `k ≥ 1`, the free loop on `k` generators is not associative: `(x₁x₁)x₁ ≠ x₁(x₁x₁)`. -/
theorem not_isAssociative {k : ℕ} (hk : 0 < k) : ¬Properties.IsAssociative (FreeLoops k) := by
  refine not_isAssociative_of_ne (x := gen ⟨0, hk⟩) (y := gen ⟨0, hk⟩) (z := gen ⟨0, hk⟩) fun h => ?_
  have h' := congrArg (toLoopFive k) h
  simp only [map_mul, toLoopFive_gen] at h'
  exact loopFive_witness h'

/-- For `k ≥ 1`, the free loop on `k` generators is not commutative: the products of `x₁x₁` and
`x₁` in the two orders differ. -/
theorem not_isCommutative {k : ℕ} (hk : 0 < k) : ¬Properties.IsCommutative (FreeLoops k) := by
  refine not_isCommutative_of_ne (x := gen ⟨0, hk⟩ * gen ⟨0, hk⟩) (y := gen ⟨0, hk⟩) fun h => ?_
  have h' := congrArg (toLoopFive k) h
  simp only [map_mul, toLoopFive_gen] at h'
  exact loopFive_witness h'

/-- The homomorphism from the free loop on `k` generators to the multiplicative group of the
integers that sends every generator to `1`. -/
def toInt (k : ℕ) : FreeLoops k →ₙ* Multiplicative ℤ :=
  PresentedLoop.lift (fun _ => Multiplicative.ofAdd 1) fun _ _ h => h.elim

/-- For `k ≥ 1`, the free loop on `k` generators is infinite, since it maps onto the integers. -/
theorem not_finite {k : ℕ} (hk : 0 < k) : ¬Finite (FreeLoops k) := by
  rw [not_finite_iff_infinite]
  have : Infinite (Multiplicative ℤ) :=
    Infinite.of_injective Multiplicative.toAdd Multiplicative.toAdd.injective
  refine Infinite.of_surjective (toInt k) fun m => ?_
  obtain ⟨t, ht⟩ := FreeTerms.exists_eval_eq
    (PresentedLoop.assign fun _ : Fin k => Multiplicative.ofAdd (1 : ℤ)) (some ⟨0, hk⟩) rfl m
  exact ⟨PresentedLoop.mk _ t, ht⟩

/-- The free loop on `k` generators is unital, with the class of the identity variable as its
identity. -/
theorem isUnital (k : ℕ) : Properties.IsUnital (FreeLoops k) :=
  isUnital_of_loop _

end FreeLoops

end Catalogue
