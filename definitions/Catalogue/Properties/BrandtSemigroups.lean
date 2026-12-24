import Catalogue.BrandtSemigroups
import Catalogue.Properties.Support.MagmasSemigroupsQuandles

/-! The properties of the Brandt semigroups `B(G, n)` that the record O000644 asserts.

* `B(G, n)` is associative (`isAssociative`): both bracketings of a product of three triples are
  `(i, ghf, s)` when the inner indices match, and `0` otherwise.
* For `n = 1` it is unital with identity `(1, 1, 1)` (`isUnital`); for `n ≥ 2` it is not unital
  (`not_isUnital`) and not commutative (`not_isCommutative`). -/

namespace Catalogue.BrandtSemigroups

open Properties

variable {G : Type*} [Group G] {n : ℕ}

/-- The Brandt semigroup `B(G, n)` is associative. -/
theorem isAssociative (G : Type*) [Group G] (n : ℕ) : IsAssociative (BrandtSemigroups G n) := by
  refine isAssociative_iff.2 fun x y z => ?_
  rcases x with _ | ⟨i, g, j⟩
  · rfl
  rcases y with _ | ⟨k, h, l⟩
  · simp only [mul_zero', zero_mul']
  rcases z with _ | ⟨r, f, s⟩
  · simp only [mul_zero']
  rw [elem_mul_elem, elem_mul_elem]
  by_cases hjk : j = k <;> by_cases hlr : l = r
  · subst hjk hlr
    simp [elem_mul_elem, mul_assoc]
  · subst hjk
    simp [elem_mul_elem, hlr, mul_zero']
  · subst hlr
    simp [elem_mul_elem, hjk, zero_mul']
  · simp [hjk, hlr, zero_mul', mul_zero']

/-- For `n = 1`, the Brandt semigroup `B(G, 1)` is unital: `(1, 1, 1)` is the identity. -/
theorem isUnital (G : Type*) [Group G] : Properties.IsUnital (BrandtSemigroups G 1) :=
  isUnital_of_one (elem 0 1 0) fun x => by
    rcases x with _ | ⟨i, g, j⟩
    · exact ⟨mul_zero' _, zero_mul' _⟩
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain rfl : j = 0 := Subsingleton.elim _ _
      simp [elem_mul_elem]

/-- For `n ≥ 2`, the Brandt semigroup `B(G, n)` is not unital: `u(a, 1, a) = (a, 1, a)` forces
`u = (a, 1, a)`, so a candidate `u` fails for the triple `(a, 1, a)` with `a` other than the first
index of `u`. -/
theorem not_isUnital (G : Type*) [Group G] {n : ℕ} (hn : 2 ≤ n) :
    ¬ Properties.IsUnital (BrandtSemigroups G n) :=
  not_isUnital_of fun u => by
    rcases u with _ | ⟨i, g, j⟩
    · exact ⟨elem ⟨0, by omega⟩ 1 ⟨0, by omega⟩, Or.inl fun h => by cases h⟩
    · obtain ⟨a, ha⟩ : ∃ a : Fin n, a ≠ i :=
        if h : i = ⟨0, by omega⟩ then ⟨⟨1, by omega⟩, by rw [h]; simp [Fin.ext_iff]⟩
        else ⟨⟨0, by omega⟩, Ne.symm h⟩
      refine ⟨elem a 1 a, Or.inl fun h => ?_⟩
      rw [elem_mul_elem] at h
      split_ifs at h
      injection h with h1
      exact ha h1.symm

/-- For `n ≥ 2`, the Brandt semigroup `B(G, n)` is not commutative:
`(1, 1, 2)(2, 1, 1) = (1, 1, 1)` and `(2, 1, 1)(1, 1, 2) = (2, 1, 2)`. -/
theorem not_isCommutative (G : Type*) [Group G] {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsCommutative (BrandtSemigroups G n) :=
  not_isCommutative_of (x := elem ⟨0, by omega⟩ 1 ⟨1, hn⟩) (y := elem ⟨1, hn⟩ 1 ⟨0, by omega⟩)
    fun h => by
      simp only [elem_mul_elem, ↓reduceIte] at h
      injection h with h1
      simp [Fin.ext_iff] at h1

end Catalogue.BrandtSemigroups
