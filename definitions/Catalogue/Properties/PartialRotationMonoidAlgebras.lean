import Catalogue.PartialRotationMonoidAlgebras
import Catalogue.Properties.Support.MatricesSemigroups

/-! The properties of the partial rotation monoid algebras `F[PRot_n]` that the record O000290
asserts, and their commutativity, which the record does not state.

* `F[PRot_n]` is associative and unital (`isAssociative`, `isUnital`), being Mathlib's monoid
  algebra of the partial rotation monoid.
* `F[PRot_n]` is commutative for `n = 1`, when `PRot_1` has the two elements `∅` and the identity
  (`isCommutative`), and not commutative for `n ≥ 2`, since the restrictions of `ρ^0` and `ρ^1` to
  `{0}`, the partial maps `0 ↦ 0` and `0 ↦ 1`, compose to the empty map in one order and to
  `0 ↦ 1` in the other (`not_isCommutative`).

The record's claim that `ℂ[PRot_n]` is semisimple, by Munn's theorem on the algebras of finite
inverse semigroups, is not proved here. -/

namespace Catalogue

open OpenTanuki Properties

namespace PartialRotationMonoidAlgebras

/-- `F[PRot_n]` is associative. -/
theorem isAssociative (n : ℕ) [NeZero n] (F : Type*) [Field F] :
    IsAssociative (PartialRotationMonoidAlgebras n F) :=
  isAssociative_of_semigroup _

/-- `F[PRot_n]` is unital, with the identity map of `ℤ/n` as its identity. -/
theorem isUnital (n : ℕ) [NeZero n] (F : Type*) [Field F] :
    Properties.IsUnital (PartialRotationMonoidAlgebras n F) :=
  isUnital_of_mulOneClass _

/-- `F[PRot_n]` is commutative for `n ≤ 1`, that is, for `n = 1`, since the elements of `PRot_1`
commute. -/
theorem isCommutative {n : ℕ} [NeZero n] (hn : n ≤ 1) (F : Type*) [Field F] :
    IsCommutative (PartialRotationMonoidAlgebras n F) := by
  obtain rfl : n = 1 := le_antisymm hn (Nat.pos_of_ne_zero (NeZero.ne n))
  exact ListMonoid.isCommutative_of_comm _
    (show ∀ x ∈ (words (List.range 2) 1).filter (IsRotation 1),
      ∀ y ∈ (words (List.range 2) 1).filter (IsRotation 1), pmul x y = pmul y x by decide)

/-- The word `v 0 ⋯ 0` with `v = j % n + 1` is the restriction of the rotation `ρ^j` to `{0}`. -/
private theorem isRotation_pointWord {n : ℕ} (j : ℕ) (hj : j < n) :
    IsRotation n (pointWord n (j % n + 1)) = true := by
  simp only [IsRotation, List.any_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range]
  refine ⟨j, hj, fun x hx => ?_⟩
  rw [getD_pointWord]
  split_ifs with h
  · exact Or.inr (by rw [h, Nat.zero_add])
  · exact Or.inl rfl

/-- `F[PRot_n]` is not commutative for `n ≥ 2`: the restrictions `0 ↦ 0` and `0 ↦ 1` of `ρ^0` and
`ρ^1` to `{0}` do not commute. -/
theorem not_isCommutative {n : ℕ} [NeZero n] (hn : 2 ≤ n) (F : Type*) [Field F] :
    ¬IsCommutative (PartialRotationMonoidAlgebras n F) := by
  have h1 := isRotation_pointWord (n := n) 0 (by omega)
  have h2 := isRotation_pointWord (n := n) 1 (by omega)
  rw [Nat.zero_mod] at h1
  rw [Nat.one_mod_eq_one.2 (by omega)] at h2
  exact ListMonoid.partialMaps_not_isCommutative hn h1 h2 F

end PartialRotationMonoidAlgebras

end Catalogue
