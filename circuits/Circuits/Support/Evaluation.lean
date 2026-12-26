import Circuits.Support.General

/-! Lemmas for the general rule of `code/circuit_to_lean.py` that evaluate linear maps given on the
basis of an algebra given by structure constants at any element, such as the value of another map. -/

namespace Circuits

open OpenTanuki Catalogue Module

variable {R : Type*} [CommRing R]

/-- In an algebra given by structure constants, coordinate `k` of the linear map that sends `e_i`
to `f i`, at an element `v`, is `∑ i, v i * f i k`. -/
theorem structAlg_constr_apply_element {d : ℕ} {T : Tensor d d d R} (f : Fin d → StructAlg R T)
    (v : StructAlg R T) (k : Fin d) :
    ((StructAlg.basis : Basis (Fin d) R (StructAlg R T)).constr R f) v k = ∑ i, v i * f i k :=
  structAlg_constr_apply f v k

/-- In a field in which `2` is invertible, `-1` is a primitive square root of unity. -/
theorem isPrimitiveRoot_neg_one_two {F : Type*} [Field F] [Invertible (2 : F)] :
    IsPrimitiveRoot (-1 : F) 2 := by
  refine ⟨by norm_num, fun l hl => ?_⟩
  rcases Nat.even_or_odd l with h | h
  · exact even_iff_two_dvd.mp h
  · rw [h.neg_one_pow] at hl
    exact absurd (by linear_combination -hl : (2 : F) = 0) (Invertible.ne_zero (2 : F))

/-- Proves the side conditions of a basis of a quotient ring by a polynomial that a circuit fixes:
its degree is at most the stated one or equal to it, its coefficient there is `1`, or it is monic. -/
macro "quotient_side" : tactic =>
  `(tactic| first
    | compute_degree!
    | monicity!
    | (simp [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one,
        Polynomial.coeff_C]; done)
    | decide)

end Circuits
