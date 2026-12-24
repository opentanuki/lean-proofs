import Catalogue.CatalanMonoidAlgebras
import Catalogue.Properties.Support.MatricesSemigroups

/-! The properties of the Catalan monoid algebras `F[C_n]` that the record O000287 asserts, and
their commutativity, which the record does not state.

* `F[C_n]` is associative and unital (`isAssociative`, `isUnital`), being Mathlib's monoid algebra
  of the Catalan monoid.
* `F[C_n]` is commutative for `n ≤ 2`, when `C_n` has at most two elements (`isCommutative`), and
  not commutative for `n ≥ 3` (`not_isCommutative`): the maps `f₁ := (2, 2, 3, 4, …, n)` and
  `f₂ := (1, 3, 3, 4, …, n)`, written as their words of values, satisfy `(f₁ ∘ f₂)(1) = 2` and
  `(f₂ ∘ f₁)(1) = 3`. -/

namespace Catalogue

open OpenTanuki Properties

namespace CatalanMonoidAlgebras

/-- `F[C_n]` is associative. -/
theorem isAssociative (n : ℕ) (F : Type*) [Field F] : IsAssociative (CatalanMonoidAlgebras n F) :=
  isAssociative_of_semigroup _

/-- `F[C_n]` is unital, with the identity map of `{1, …, n}` as its identity. -/
theorem isUnital (n : ℕ) (F : Type*) [Field F] :
    Properties.IsUnital (CatalanMonoidAlgebras n F) :=
  isUnital_of_mulOneClass _

/-- `F[C_n]` is commutative for `n ≤ 2`, since the elements of `C_n` then commute. -/
theorem isCommutative {n : ℕ} (hn : n ≤ 2) (F : Type*) [Field F] :
    IsCommutative (CatalanMonoidAlgebras n F) := by
  refine ListMonoid.isCommutative_of_comm _ ?_
  interval_cases n <;> decide

/-- The entry at position `i < n` of the word `List.ofFn f` is `f i`. -/
private theorem getD_ofFn {n : ℕ} (f : Fin n → ℕ) (i : ℕ) (hi : i < n) :
    (List.ofFn f).getD i 0 = f ⟨i, hi⟩ := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- A word `List.ofFn f` of length `n` with nonzero, weakly increasing values `f i ≤ n` and
`f i ≥ i + 1` is an element of `C_n`. -/
private theorem ofFn_mem {n : ℕ} (f : Fin n → ℕ) (hle : ∀ i, f i ≤ n)
    (hge : ∀ i : Fin n, (i : ℕ) + 1 ≤ f i)
    (hmono : ∀ i j : Fin n, i < j → f i ≤ f j) : List.ofFn f ∈ (monoid n).elems := by
  refine ListMonoid.mem_partialMaps.2 ⟨List.length_ofFn, fun u hu => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hu
    exact hle i
  · simp only [IsCatalan, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range]
    refine ⟨⟨fun u hu => ?_, List.pairwise_ofFn.2 hmono⟩, fun i hi => ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hu
      have := hge i
      omega
    · rw [getD_ofFn f i hi]
      exact hge ⟨i, hi⟩

/-- `F[C_n]` is not commutative for `n ≥ 3`: the maps `f₁ := (2, 2, 3, 4, …, n)` and
`f₂ := (1, 3, 3, 4, …, n)` satisfy `(f₁ ∘ f₂)(1) = 2` and `(f₂ ∘ f₁)(1) = 3`. -/
theorem not_isCommutative {n : ℕ} (hn : 3 ≤ n) (F : Type*) [Field F] :
    ¬IsCommutative (CatalanMonoidAlgebras n F) := by
  let f₁ : Fin n → ℕ := fun i => if (i : ℕ) = 0 then 2 else i + 1
  let f₂ : Fin n → ℕ := fun i => if (i : ℕ) = 1 then 3 else i + 1
  have h₁ : List.ofFn f₁ ∈ (monoid n).elems := ofFn_mem f₁ (fun i => by simp only [f₁]; split <;> omega)
    (fun i => by simp only [f₁]; split <;> omega)
    (fun i j hij => by simp only [f₁, Fin.lt_def] at hij ⊢; split <;> split <;> omega)
  have h₂ : List.ofFn f₂ ∈ (monoid n).elems := ofFn_mem f₂ (fun i => by simp only [f₂]; split <;> omega)
    (fun i => by simp only [f₂]; split <;> omega)
    (fun i j hij => by simp only [f₂, Fin.lt_def] at hij ⊢; split <;> split <;> omega)
  refine ListMonoid.not_isCommutative _ h₁ h₂ fun h => ?_
  have h' : pmul (List.ofFn f₁) (List.ofFn f₂) = pmul (List.ofFn f₂) (List.ofFn f₁) := h
  have hn0 : 0 < n := by omega
  have h0 : (pmul (List.ofFn f₁) (List.ofFn f₂)).getD 0 0 =
      (pmul (List.ofFn f₂) (List.ofFn f₁)).getD 0 0 := by rw [h']
  rw [getD_pmul, getD_pmul, getD_ofFn f₂ 0 hn0, getD_ofFn f₁ 0 hn0] at h0
  have e₁ : f₁ ⟨0, hn0⟩ = 2 := by simp [f₁]
  have e₂ : f₂ ⟨0, hn0⟩ = 1 := by simp [f₂]
  rw [e₁, e₂, ite_eq_right one_ne_zero, ite_eq_right two_ne_zero,
    getD_ofFn f₁ (1 - 1) (by omega), getD_ofFn f₂ (2 - 1) (by omega)] at h0
  simp [f₁, f₂] at h0

end CatalanMonoidAlgebras

end Catalogue
