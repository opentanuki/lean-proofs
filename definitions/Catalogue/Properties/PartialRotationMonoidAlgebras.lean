import Catalogue.PartialRotationMonoidAlgebras
import Catalogue.Properties.Support.MatricesSemigroups
import Catalogue.Properties.Support.UnprovedAlgebrasRook

/-! The properties of the partial rotation monoid algebras `F[PRot_n]` that the record O000290
asserts, and their commutativity, which the record does not state.

* `F[PRot_n]` is associative and unital (`isAssociative`, `isUnital`), being Mathlib's monoid
  algebra of the partial rotation monoid.
* `F[PRot_n]` is commutative for `n = 1`, when `PRot_1` has the two elements `∅` and the identity
  (`isCommutative`), and not commutative for `n ≥ 2`, since the restrictions of `ρ^0` and `ρ^1` to
  `{0}`, the partial maps `0 ↦ 0` and `0 ↦ 1`, compose to the empty map in one order and to
  `0 ↦ 1` in the other (`not_isCommutative`).

* `ℂ[PRot_n]` is semisimple (`isSemisimple`), as the record asserts: a restriction of a rotation
  is injective (`isInjWord`), and the inverse of a restriction of `ρ^j` is a restriction of
  `ρ^((n - j) mod n)` (`rotate_inv`, `isRotation_invWord`), so
  `Catalogue.Properties.UnprovedAlgebras.isSemisimple_partialMaps` applies. -/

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

section Semisimple

open Properties.UnprovedAlgebras

/-- Undoing a rotation by `j` of `ℤ/n` is a rotation by `(n - j) mod n`. -/
theorem rotate_inv {n x j y : ℕ} (hx : x < n) (hj : j < n)
    (hy : y = (x + j) % n) : (y + (n - j) % n) % n = x := by
  rw [hy, ← Nat.add_mod, show x + j + (n - j) = x + n by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hx]

/-- A rotation word of length `n` is injective. -/
theorem isInjWord {n : ℕ} {f : List ℕ} (hl : f.length = n)
    (hf : IsRotation n f = true) : IsInjWord f := by
  simp only [IsRotation, List.any_eq_true, List.all_eq_true,
    decide_eq_true_eq, List.mem_range] at hf
  obtain ⟨j, hj, hfj⟩ := hf
  unfold IsInjWord
  rw [List.nodup_iff_pairwise_ne]
  refine pairwise_filter_of_getD fun a b hab hb ha0 hb0 heq => ?_
  rw [hl] at hb
  have h1 := (hfj a (by omega)).resolve_left ha0
  have h2 := (hfj b hb).resolve_left hb0
  rw [h1, h2] at heq
  have hmod : (a + j) % n = (b + j) % n := by omega
  have := Nat.ModEq.add_right_cancel' j hmod
  unfold Nat.ModEq at this
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb] at this
  omega

/-- The inverse word of a restriction of a rotation is a restriction of a rotation. -/
theorem isRotation_invWord {n : ℕ} [NeZero n] {f : List ℕ}
    (hl : f.length = n) (hf : IsRotation n f = true) :
    IsRotation n (invWord n f) = true := by
  have hinj := isInjWord hl hf
  simp only [IsRotation, List.any_eq_true, List.all_eq_true,
    decide_eq_true_eq, List.mem_range] at hf ⊢
  obtain ⟨j, hj, hfj⟩ := hf
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  refine ⟨(n - j) % n, Nat.mod_lt _ hn, fun y hy => ?_⟩
  rw [getD_invWord f ⟨y, hy⟩]
  by_cases h0 : invVal n f ⟨y, hy⟩ = 0
  · exact Or.inl h0
  · right
    obtain ⟨x, hx, hfx⟩ := exists_of_invVal_ne_zero hinj ⟨y, hy⟩ h0
    rw [hx]
    simp only at hfx
    have := (hfj x x.2).resolve_left (by omega)
    rw [rotate_inv x.2 hj (by omega)]

/-- The complex partial rotation monoid algebra `ℂ[PRot_n]` is semisimple. -/
theorem isSemisimple (n : ℕ) [NeZero n] :
    IsSemisimple (PartialRotationMonoidAlgebras n ℂ) :=
  isSemisimple_partialMaps (fun _ hl _ hf => isInjWord hl hf)
    (fun _ hl _ hf => isRotation_invWord hl hf)

end Semisimple

end PartialRotationMonoidAlgebras

end Catalogue
