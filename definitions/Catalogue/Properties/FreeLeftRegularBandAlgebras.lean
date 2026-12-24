import Catalogue.FreeLeftRegularBandAlgebras
import Catalogue.Properties.Support.MatricesSemigroups

/-! The properties of the free left regular band algebras `F[𝓕_n]` that the record O000294
asserts, and their commutativity, which the record does not state.

* `F[𝓕_n]` is associative and unital (`isAssociative`, `isUnital`), being Mathlib's monoid
  algebra of the free left regular band monoid, with the empty word as identity.
* `F[𝓕_n]` is commutative for `n ≤ 1`, when `𝓕_n` has at most the two words `∅` and `1`
  (`isCommutative`), and not commutative for `n ≥ 2`, since `1 · 2 = 12` and `2 · 1 = 21`
  (`not_isCommutative`). -/

namespace Catalogue

open OpenTanuki Properties

namespace FreeLeftRegularBandAlgebras

/-- `F[𝓕_n]` is associative. -/
theorem isAssociative (n : ℕ) (F : Type*) [Field F] :
    IsAssociative (FreeLeftRegularBandAlgebras n F) :=
  isAssociative_of_semigroup _

/-- `F[𝓕_n]` is unital, with the empty word as its identity. -/
theorem isUnital (n : ℕ) (F : Type*) [Field F] :
    Properties.IsUnital (FreeLeftRegularBandAlgebras n F) :=
  isUnital_of_mulOneClass _

/-- `F[𝓕_n]` is commutative for `n ≤ 1`, since the words of `𝓕_n` then commute. -/
theorem isCommutative {n : ℕ} (hn : n ≤ 1) (F : Type*) [Field F] :
    IsCommutative (FreeLeftRegularBandAlgebras n F) := by
  refine ListMonoid.isCommutative_of_comm _ ?_
  interval_cases n <;> decide

/-- `F[𝓕_n]` is not commutative for `n ≥ 2`: the one-letter words satisfy `1 · 2 = 12` and
`2 · 1 = 21`. -/
theorem not_isCommutative {n : ℕ} (hn : 2 ≤ n) (F : Type*) [Field F] :
    ¬IsCommutative (FreeLeftRegularBandAlgebras n F) := by
  have hl : ∀ v, 1 ≤ v → v ≤ n → v ∈ pid n := fun v h1 h2 =>
    List.mem_map.2 ⟨v - 1, List.mem_range.2 (by omega), by omega⟩
  have hmem : ∀ v, 1 ≤ v → v ≤ n → [v] ∈ (FreeLeftRegularBandAlgebras.monoid n).elems :=
    fun v h1 h2 => mem_elems.2 ⟨List.nodup_singleton v, fun a ha => by
      rw [List.mem_singleton.1 ha]; exact hl v h1 h2⟩
  refine ListMonoid.not_isCommutative _ (hmem 1 le_rfl (by omega)) (hmem 2 (by omega) hn) ?_
  show FreeLeftRegularBandAlgebras.mul [1] [2] ≠ FreeLeftRegularBandAlgebras.mul [2] [1]
  decide

end FreeLeftRegularBandAlgebras

end Catalogue
