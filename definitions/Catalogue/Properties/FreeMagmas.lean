import Catalogue.FreeMagmas
import Catalogue.Properties.Support.MagmasSemigroupsQuandles

/-! The properties of the free magmas `M_k` that the record O000630 asserts, for `k ≥ 1`.

* `M_k` is not associative and not commutative (`not_isAssociative`, `not_isCommutative`): the
  words `(x_1x_1)x_1` and `x_1(x_1x_1)` are different bracketings (`mul_mul_ne`).
* `M_k` is not unital (`not_isUnital`): a product `ux_1` is never the letter `x_1`.
* `M_k` is infinite (`not_finite`): the left-bracketed powers of `x_1` have every degree. -/

namespace Catalogue.FreeMagmas

open Properties

/-- Every word of `M_k` has positive degree. -/
theorem length_pos {k : ℕ} : ∀ x : FreeMagmas k, 0 < x.length
  | .of _ => Nat.one_pos
  | .mul x _ => Nat.lt_of_lt_of_le (length_pos x) (Nat.le_add_right _ _)

/-- For every word `x` of `M_k`, `(xx)x ≠ x(xx)`: equal products would have equal factors, so
`xx = x`, which fails because `xx` has twice the degree of `x`. -/
theorem mul_mul_ne {k : ℕ} (x : FreeMagmas k) : x * x * x ≠ x * (x * x) := by
  intro h
  simp only [← FreeMagma.mul_eq] at h
  injection h with h1 h2
  have h3 := congrArg FreeMagma.length h1
  have h4 := length_pos x
  simp only [FreeMagma.length] at h3
  omega

/-- For `k ≥ 1` the free magma `M_k` is not associative: `(x_1x_1)x_1 ≠ x_1(x_1x_1)`. -/
theorem not_isAssociative {k : ℕ} (hk : 0 < k) : ¬ IsAssociative (FreeMagmas k) :=
  not_isAssociative_of (mul_mul_ne (FreeMagma.of ⟨0, hk⟩))

/-- For `k ≥ 1` the free magma `M_k` is not commutative: the products of `x_1` and `x_1x_1` in
the two orders are the different words `x_1(x_1x_1)` and `(x_1x_1)x_1`. -/
theorem not_isCommutative {k : ℕ} (hk : 0 < k) : ¬ IsCommutative (FreeMagmas k) :=
  not_isCommutative_of (x := FreeMagma.of ⟨0, hk⟩) (y := FreeMagma.of ⟨0, hk⟩ * FreeMagma.of ⟨0, hk⟩)
    (mul_mul_ne _).symm

/-- For `k ≥ 1` the free magma `M_k` is not unital: for every word `u`, the product `ux_1` is a
product of two words and not the letter `x_1`. -/
theorem not_isUnital {k : ℕ} (hk : 0 < k) : ¬ Properties.IsUnital (FreeMagmas k) :=
  not_isUnital_of fun u => ⟨FreeMagma.of ⟨0, hk⟩, Or.inl fun h => by
    simp only [← FreeMagma.mul_eq] at h
    cases h⟩

/-- The left-bracketed power `x^{n+1} := (⋯(xx)⋯)x` of a word `x` has `n + 1` times its degree. -/
theorem length_iterate {k : ℕ} (x : FreeMagmas k) (n : ℕ) :
    ((fun w : FreeMagmas k => w * x)^[n] x).length = (n + 1) * x.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← FreeMagma.mul_eq, FreeMagma.length, ih]
    ring

/-- For `k ≥ 1` the free magma `M_k` is infinite: the left-bracketed powers of `x_1` have the
degrees `1, 2, 3, …`. -/
theorem not_finite {k : ℕ} (hk : 0 < k) : ¬ Finite (FreeMagmas k) := by
  rw [not_finite_iff_infinite]
  refine Infinite.of_injective (fun n => (fun w : FreeMagmas k => w * FreeMagma.of ⟨0, hk⟩)^[n]
    (FreeMagma.of ⟨0, hk⟩)) fun m n h => ?_
  have := congrArg FreeMagma.length h
  simp only [length_iterate, FreeMagma.length, mul_one] at this
  omega

end Catalogue.FreeMagmas
