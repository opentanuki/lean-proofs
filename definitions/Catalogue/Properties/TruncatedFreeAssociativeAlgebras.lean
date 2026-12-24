import Catalogue.TruncatedFreeAssociativeAlgebras
import Catalogue.Properties.Support.LocalQuiverHopf

/-! The properties of the truncated free associative algebras `R⟨x_1, …, x_r⟩_{≤ d}` that the
record O000117 asserts.

* The algebra is unital, with the empty word as identity (`isUnital`), and associative
  (`isAssociative`), over every commutative ring `R`.
* For `r ≤ 1` it is commutative (`isCommutative`): every word is a power of the one letter, and
  powers commute.
* For `r ≥ 2` and `d ≥ 2`, over every nonzero commutative ring, it is not commutative
  (`not_isCommutative`): the words `x_1 x_2` and `x_2 x_1` are distinct basis elements
  (`word_witness`).
* Over every field `K` it is local (`isLocal`): the length of words is a weight that the product
  does not lower, and the empty word is the only word of length `0`. -/

namespace Catalogue

open OpenTanuki Finset Properties Properties.LocalQuiverHopf HopfQuiverLocal

namespace TruncatedFreeAssociativeAlgebras

/-- `R⟨x_1, …, x_r⟩_{≤ d}` is unital, with the empty word as identity, over every commutative ring
`R`. -/
theorem isUnital (r d : ℕ) (R : Type*) [CommRing R] :
    Properties.IsUnital (TruncatedFreeAssociativeAlgebras r d R) :=
  isUnital_ring

/-- `R⟨x_1, …, x_r⟩_{≤ d}` is associative over every commutative ring `R`. -/
theorem isAssociative (r d : ℕ) (R : Type*) [CommRing R] :
    IsAssociative (TruncatedFreeAssociativeAlgebras r d R) :=
  isAssociative_ring

/-- The structure constants are `1` on concatenations and `0` otherwise. -/
theorem tensor_apply {r d : ℕ} {R : Type*} [CommRing R] (a b c) :
    tensor r d R a b c =
      if IsConcat r d (wordEquiv r d a) (wordEquiv r d b) (wordEquiv r d c) then 1 else 0 :=
  rfl

/-- For `r ≤ 1` every word is stored with the number `0`, since `N < r^l ≤ 1`. -/
theorem word_num_eq_zero {r d : ℕ} (hr : r ≤ 1) (u : Word r d) : (u.2 : ℕ) = 0 := by
  have h := u.2.isLt
  have h1 : r ^ (u.1 : ℕ) ≤ 1 := pow_le_one₀ (Nat.zero_le r) hr
  omega

/-- For `r ≤ 1`, `R⟨x_1, …, x_r⟩_{≤ d}` is commutative over every commutative ring `R`: words
are powers of a single letter. -/
theorem isCommutative {r : ℕ} (hr : r ≤ 1) (d : ℕ) (R : Type*) [CommRing R] :
    IsCommutative (TruncatedFreeAssociativeAlgebras r d R) :=
  StructAlg.isCommutative_iff_tensor.2 fun a b c => by
    rw [tensor_apply, tensor_apply]
    congr 1
    simp only [IsConcat, word_num_eq_zero hr, zero_mul, add_zero, Nat.add_comm]

/-- The letter `x_{i+1}` as a word of length `1`, for `i < r` and `d ≥ 1`. -/
def letter {r d : ℕ} (hd : 1 ≤ d) (i : ℕ) (hi : i < r) : Word r d :=
  ⟨⟨1, by omega⟩, ⟨i, by simpa using hi⟩⟩

/-- For `r ≥ 2` and `d ≥ 2`, the word `x_1 x_2` is the product of the letters `x_1` and `x_2`
and not the product of `x_2` and `x_1`: the structure constants of `x_1 x_2` and of `x_2 x_1` at
`x_1 x_2` are `1` and `0`. -/
theorem word_witness {r d : ℕ} (hr : 2 ≤ r) (hd : 2 ≤ d) (R : Type*) [CommRing R] :
    ∃ a b c, tensor r d R a b c = 1 ∧ tensor r d R b a c = 0 := by
  let w12 : Word r d := ⟨⟨2, by omega⟩, ⟨1, by
    show 1 < r ^ 2
    nlinarith⟩⟩
  refine ⟨(wordEquiv r d).symm (letter (by omega) 0 (by omega)),
    (wordEquiv r d).symm (letter (by omega) 1 (by omega)), (wordEquiv r d).symm w12, ?_, ?_⟩
  · rw [tensor_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      ite_eq_left]
    exact ⟨rfl, by simp [letter, w12]⟩
  · rw [tensor_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      ite_eq_right]
    rintro ⟨-, h⟩
    simp only [letter, w12, pow_one, one_mul, add_zero] at h
    omega

/-- For `r ≥ 2` and `d ≥ 2`, `R⟨x_1, …, x_r⟩_{≤ d}` is not commutative over every nonzero
commutative ring `R`: `x_1 x_2 ≠ x_2 x_1`. -/
theorem not_isCommutative {r d : ℕ} (hr : 2 ≤ r) (hd : 2 ≤ d) (R : Type*) [CommRing R]
    [Nontrivial R] : ¬IsCommutative (TruncatedFreeAssociativeAlgebras r d R) := by
  obtain ⟨a, b, c, h1, h0⟩ := word_witness hr hd R
  exact not_isCommutative_of_tensor (i := a) (j := b) (k := c) (by rw [h1, h0]; exact one_ne_zero)

/-- A word of length `0` is the empty word. -/
theorem eq_emptyWord {r d : ℕ} (u : Word r d) (h : (u.1 : ℕ) = 0) : u = emptyWord r d := by
  obtain ⟨l, N⟩ := u
  obtain rfl : l = 0 := Fin.ext h
  have hN : (N : ℕ) = 0 := by have := N.isLt; simp only [Fin.val_zero, pow_zero] at this; omega
  obtain rfl : N = ⟨0, by simp⟩ := Fin.ext hN
  rfl

/-- Over every field `K`, `R⟨x_1, …, x_r⟩_{≤ d}` is local: the words of positive length span a
nilpotent two-sided ideal whose quotient is `K`. -/
theorem isLocal (r d : ℕ) (K : Type*) [Field K] :
    IsLocal (TruncatedFreeAssociativeAlgebras r d K) :=
  isLocal_of_weight_field _ _ _ _ ((wordEquiv r d).symm (emptyWord r d)) (fun k => by
      show (if wordEquiv r d k = emptyWord r d then (1 : K) else 0) = _
      simp only [← Equiv.eq_symm_apply])
    (fun a => ((wordEquiv r d a).1 : ℕ))
    (fun k => ⟨fun h => (Equiv.eq_symm_apply _).2 (eq_emptyWord _ h),
      fun h => by rw [h, Equiv.apply_symm_apply]; rfl⟩)
    (fun a b c h => by
      rw [tensor_apply, ne_eq, ite_eq_right_iff, not_forall] at h
      obtain ⟨h, -⟩ := h
      exact h.1.le)

end TruncatedFreeAssociativeAlgebras

end Catalogue
