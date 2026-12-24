import Catalogue.FullTransformationMonoidAlgebras
import Catalogue.Properties.Support.MatricesSemigroups

/-! The properties of the full transformation monoid algebras `F[T_n]` that the record O000296
asserts, and their commutativity, which the record does not state.

* `F[T_n]` is associative and unital (`isAssociative`, `isUnital`), being Mathlib's monoid
  algebra of the full transformation monoid.
* `F[T_n]` is commutative for `n ≤ 1`, when `T_n` has one element (`isCommutative`), and not
  commutative for `n ≥ 2`, since the constant maps `c_1` and `c_2` with values `1` and `2` satisfy
  `c_1 ∘ c_2 = c_1` and `c_2 ∘ c_1 = c_2` (`not_isCommutative`). -/

namespace Catalogue

open OpenTanuki Properties

namespace FullTransformationMonoidAlgebras

/-- `F[T_n]` is associative. -/
theorem isAssociative (n : ℕ) (F : Type*) [Field F] :
    IsAssociative (FullTransformationMonoidAlgebras n F) :=
  isAssociative_of_semigroup _

/-- `F[T_n]` is unital, with the identity map of `{1, …, n}` as its identity. -/
theorem isUnital (n : ℕ) (F : Type*) [Field F] :
    Properties.IsUnital (FullTransformationMonoidAlgebras n F) :=
  isUnital_of_mulOneClass _

/-- `F[T_n]` is commutative for `n ≤ 1`, since `T_n` then has a single element. -/
theorem isCommutative {n : ℕ} (hn : n ≤ 1) (F : Type*) [Field F] :
    IsCommutative (FullTransformationMonoidAlgebras n F) := by
  refine ListMonoid.isCommutative_of_comm _ ?_
  interval_cases n <;> decide

/-- `F[T_n]` is not commutative for `n ≥ 2`: the constant maps `c_1` and `c_2` with values `1` and
`2` satisfy `c_1 ∘ c_2 = c_1` and `c_2 ∘ c_1 = c_2`. -/
theorem not_isCommutative {n : ℕ} (hn : 2 ≤ n) (F : Type*) [Field F] :
    ¬IsCommutative (FullTransformationMonoidAlgebras n F) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hmem : ∀ v, 1 ≤ v → v ≤ m + 2 → List.replicate (m + 2) v ∈ (monoid (m + 2)).elems :=
    fun v hv1 hv2 => ListMonoid.mem_partialMaps.2 ⟨by simp, fun u hu => by
      rw [List.eq_of_mem_replicate hu]; exact hv2, by simp [IsTotal]; omega⟩
  refine ListMonoid.not_isCommutative _ (hmem 1 le_rfl (by omega)) (hmem 2 (by omega) (by omega)) ?_
  show pmul _ _ ≠ pmul _ _
  simp [pmul, List.replicate_succ]

end FullTransformationMonoidAlgebras

end Catalogue
