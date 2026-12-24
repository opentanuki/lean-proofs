import Catalogue.FreeQuasigroups
import Catalogue.AffineQuasigroups
import Catalogue.Properties.Support.LoopsQuasigroups

/-! The properties of the free quasigroups that the record O000618 asserts, for `k ≥ 1` generators.

* The homomorphism to the quasigroup `ℤ/3` with `x · y := 2x + y`, the affine quasigroup
  `Aff(ℤ/3; -1, 1, 0)`, that sends every generator to `1` (`toZ3`) sends `(x₁x₁)x₁` to `1`,
  `x₁(x₁x₁)` to `2`, and `x₁x₁` to `0`. So the free quasigroup is not associative
  (`not_isAssociative`), not commutative, since `(x₁x₁)x₁` and `x₁(x₁x₁)` are the products of
  `x₁x₁` and `x₁` in the two orders (`not_isCommutative`), and not idempotent
  (`not_isIdempotent`).
* The homomorphism to the multiplicative group of the integers that sends every generator to `1`
  is surjective, so the free quasigroup is infinite (`not_finite`). -/

namespace Catalogue

open OpenTanuki Structures Properties

namespace FreeQuasigroups

/-- The quasigroup `ℤ/3` with the product `x · y := 2x + y`, which is `Aff(ℤ/3; -1, 1, 0)`. -/
abbrev Z3 : Type := AffineQuasigroups (ZMod 3) (-1) 1 0

/-- The element `1` of the quasigroup `ℤ/3` with `x · y := 2x + y`. -/
def z3One : Z3 := AffineQuasigroups.mk (-1) 1 0 (1 : ZMod 3)

/-- In `ℤ/3` with `x · y := 2x + y`, `(1 · 1) · 1 = 1` and `1 · (1 · 1) = 2`. -/
theorem z3_witness : z3One * z3One * z3One ≠ z3One * (z3One * z3One) := by
  decide +kernel

/-- In `ℤ/3` with `x · y := 2x + y`, `1 · 1 = 0`. -/
theorem z3_not_idempotent : z3One * z3One ≠ z3One := by
  decide +kernel

/-- The homomorphism from the free quasigroup on `k` generators to `ℤ/3` with `x · y := 2x + y`
that sends every generator to `1`. -/
def toZ3 (k : ℕ) : FreeQuasigroups k →ₙ* Z3 :=
  PresentedQuasigroup.lift (fun _ => z3One) fun _ _ h => h.elim

/-- The homomorphism `toZ3` sends every generator to `1`. -/
theorem toZ3_gen {k : ℕ} (i : Fin k) : toZ3 k (gen i) = z3One :=
  rfl

/-- For `k ≥ 1`, the free quasigroup on `k` generators is not associative:
`(x₁x₁)x₁ ≠ x₁(x₁x₁)`. -/
theorem not_isAssociative {k : ℕ} (hk : 0 < k) : ¬Properties.IsAssociative (FreeQuasigroups k) := by
  refine not_isAssociative_of_ne (x := gen ⟨0, hk⟩) (y := gen ⟨0, hk⟩) (z := gen ⟨0, hk⟩) fun h => ?_
  have h' := congrArg (toZ3 k) h
  simp only [map_mul, toZ3_gen] at h'
  exact z3_witness h'

/-- For `k ≥ 1`, the free quasigroup on `k` generators is not commutative: the products of
`x₁x₁` and `x₁` in the two orders differ. -/
theorem not_isCommutative {k : ℕ} (hk : 0 < k) : ¬Properties.IsCommutative (FreeQuasigroups k) := by
  refine not_isCommutative_of_ne (x := gen ⟨0, hk⟩ * gen ⟨0, hk⟩) (y := gen ⟨0, hk⟩) fun h => ?_
  have h' := congrArg (toZ3 k) h
  simp only [map_mul, toZ3_gen] at h'
  exact z3_witness h'

/-- For `k ≥ 1`, the free quasigroup on `k` generators is not idempotent: `x₁x₁ ≠ x₁`. -/
theorem not_isIdempotent {k : ℕ} (hk : 0 < k) : ¬IsIdempotent (FreeQuasigroups k) := by
  intro h
  have h' := congrArg (toZ3 k) (h (gen ⟨0, hk⟩))
  simp only [map_mul, toZ3_gen] at h'
  exact z3_not_idempotent h'

/-- The homomorphism from the free quasigroup on `k` generators to the multiplicative group of the
integers that sends every generator to `1`. -/
def toInt (k : ℕ) : FreeQuasigroups k →ₙ* Multiplicative ℤ :=
  PresentedQuasigroup.lift (fun _ => Multiplicative.ofAdd 1) fun _ _ h => h.elim

/-- For `k ≥ 1`, the free quasigroup on `k` generators is infinite, since it maps onto the
integers. -/
theorem not_finite {k : ℕ} (hk : 0 < k) : ¬Finite (FreeQuasigroups k) := by
  rw [not_finite_iff_infinite]
  have : Infinite (Multiplicative ℤ) :=
    Infinite.of_injective Multiplicative.toAdd Multiplicative.toAdd.injective
  refine Infinite.of_surjective (toInt k) fun m => ?_
  obtain ⟨t, ht⟩ := FreeTerms.exists_eval_eq (fun _ => Multiplicative.ofAdd 1) (⟨0, hk⟩ : Fin k)
    rfl m
  exact ⟨PresentedQuasigroup.mk _ t, ht⟩

end FreeQuasigroups

end Catalogue
