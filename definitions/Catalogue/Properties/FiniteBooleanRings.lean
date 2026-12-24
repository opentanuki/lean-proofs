import Catalogue.FiniteBooleanRings
import Catalogue.Properties.Support.Rings
import Catalogue.Properties.Support.Identities
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.LocalRing.NonLocalRing

/-! The properties of the finite Boolean rings `𝔽_2^n` that the record O000955 asserts.

* `𝔽_2^n` is unital, associative, commutative, and finite (`isUnital`, `isAssociative`,
  `isCommutative`, `isFiniteRing`), hence Artinian and noetherian (`isArtinianRing`,
  `isNoetherianRing`).
* Every element satisfies `a^2 = a` (`isIdempotent`), so `𝔽_2^n` is reduced (`isReducedRing`) and,
  being Artinian, semisimple (`isSemisimple`).
* `𝔽_2^n` is Frobenius over `𝔽_2` with the linear form `a ↦ ∑ i, a_i` (`isFrobenius`).
* `𝔽_2^1 ≅ 𝔽_2` is a field and local (`isField_one`, `isLocal_one`), while for `n ≥ 2` the
  idempotents `e_1` and `e_2` show that `𝔽_2^n` is neither a field nor local (`not_isField`,
  `not_isLocal`). -/

namespace Catalogue.FiniteBooleanRings

open Properties

/-- Let `n` be a natural number. Then `𝔽_2^n` is unital, with identity `e_1 + ⋯ + e_n`. -/
theorem isUnital (n : ℕ) : Properties.IsUnital (FiniteBooleanRings n) :=
  isUnital_of_mulOneClass

/-- Let `n` be a natural number. Then `𝔽_2^n` is associative. -/
theorem isAssociative (n : ℕ) : IsAssociative (FiniteBooleanRings n) :=
  isAssociative_of_semigroup

/-- Let `n` be a natural number. Then `𝔽_2^n` is commutative. -/
theorem isCommutative (n : ℕ) : IsCommutative (FiniteBooleanRings n) :=
  isCommutative_of_commMagma

/-- Let `n` be a natural number. Then `𝔽_2^n` is finite, with `2^n` elements. -/
theorem isFiniteRing (n : ℕ) : IsFiniteRing (FiniteBooleanRings n) :=
  inferInstanceAs (Finite (Fin n → ZMod 2))

/-- Let `n` be a natural number. Then `𝔽_2^n` is Artinian, being finite. -/
theorem isArtinianRing (n : ℕ) : IsArtinianRing (FiniteBooleanRings n) :=
  isArtinian_of_finite

/-- Let `n` be a natural number. Then `𝔽_2^n` is noetherian, being finite. -/
theorem isNoetherianRing (n : ℕ) : IsNoetherianRing (FiniteBooleanRings n) :=
  isNoetherian_of_finite _ _

/-- Let `n` be a natural number. Then every element `a` of `𝔽_2^n` satisfies `a^2 = a`. -/
theorem isIdempotent (n : ℕ) : IsIdempotent (FiniteBooleanRings n) := fun x =>
  funext fun i => by
    change x i * x i = x i
    generalize x i = a
    revert a
    decide

/-- Let `n` be a natural number. Then `𝔽_2^n` is reduced, since `a^m = a` for every `m ≥ 1`. -/
theorem isReducedRing (n : ℕ) : IsReducedRing (FiniteBooleanRings n) := by
  refine ⟨fun x ⟨m, hm⟩ => ?_⟩
  have hpow : ∀ k : ℕ, x ^ (k + 1) = x := by
    intro k
    induction k with
    | zero => rw [zero_add, pow_one]
    | succ k ih => rw [pow_succ, ih, isIdempotent n x]
  rcases m with _ | k
  · rw [pow_zero] at hm
    have := subsingleton_of_zero_eq_one hm.symm
    exact Subsingleton.elim x 0
  · rwa [hpow k] at hm

/-- Let `n` be a natural number. Then `𝔽_2^n` is semisimple, being Artinian and reduced. -/
theorem isSemisimple (n : ℕ) : IsSemisimple (FiniteBooleanRings n) := by
  have : IsReduced (FiniteBooleanRings n) := isReducedRing n
  have : IsArtinianRing (FiniteBooleanRings n) := isArtinianRing n
  exact IsArtinianRing.isSemisimpleRing_of_isReduced _

/-- Let `n` be a natural number. Then `𝔽_2^n` is Frobenius over `𝔽_2`: for the linear form
`φ(a) := ∑ i, a_i`, the value `φ(a e_i) = a_i` shows that `(a, b) ↦ φ(ab)` is nondegenerate. -/
theorem isFrobenius (n : ℕ) : IsFrobenius (ZMod 2) (FiniteBooleanRings n) := by
  let φ : FiniteBooleanRings n →ₗ[ZMod 2] ZMod 2 := ∑ i, LinearMap.proj i
  refine isFrobenius_of_left φ fun a ha => funext fun i => ?_
  have := ha (Pi.single i 1)
  simpa [φ, Pi.single_apply, mul_ite, mul_one, mul_zero] using this

/-- `𝔽_2^1 ≅ 𝔽_2` is a field. -/
theorem isField_one : Properties.IsField (FiniteBooleanRings 1) :=
  (isField_congr (RingEquiv.piUnique fun _ : Fin 1 => ZMod 2).toMulEquiv).2
    (Field.toIsField (ZMod 2))

/-- `𝔽_2^1 ≅ 𝔽_2` is local. -/
theorem isLocal_one : IsLocal (FiniteBooleanRings 1) :=
  (isLocal_congr (RingEquiv.piUnique fun _ : Fin 1 => ZMod 2)).2
    (inferInstanceAs (IsLocalRing (ZMod 2)))

/-- Let `n ≥ 2`. Then `𝔽_2^n` is not a field, since the nonzero elements `e_1` and `e_2` satisfy
`e_1 e_2 = 0`. -/
theorem not_isField {n : ℕ} (hn : 2 ≤ n) : ¬Properties.IsField (FiniteBooleanRings n) := by
  intro h
  let := h.toField
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  have h0 : (Pi.single i 1 : FiniteBooleanRings n) * Pi.single j 1 = 0 := by
    funext k
    simp only [Pi.mul_apply, Pi.single_apply, Pi.zero_apply]
    split_ifs with h1 h2 <;> first | rfl | exact absurd (h1.symm.trans h2) hij
  rcases mul_eq_zero.1 h0 with h1 | h1
  · simpa using congrFun h1 i
  · simpa using congrFun h1 j

/-- Let `n ≥ 2`. Then `𝔽_2^n` is not local, being a product of at least two nonzero rings. -/
theorem not_isLocal {n : ℕ} (hn : 2 ≤ n) : ¬IsLocal (FiniteBooleanRings n) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  exact IsLocalRing.not_isLocalRing_of_nontrivial_pi _

end Catalogue.FiniteBooleanRings
