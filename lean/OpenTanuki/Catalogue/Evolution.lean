import OpenTanuki.Catalogue.IntCertificates

/-! The multiplication of the evolution algebra `E(A)` of an integer matrix `A`, with
`e_i e_i = ∑_j A i j e_j` and `e_i e_j = 0` for `i ≠ j`. Its `d` products `x_i y_i` give a
decomposition of length `d`, so its multiplicative complexity is at most `d`. -/

namespace OpenTanuki

open Finset

namespace Tensor

/-- The multiplication of the evolution algebra `E(A)` in its natural basis. -/
def evolution (R : Type*) [CommRing R] {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) : Tensor d d d R :=
  fun i j k => if i = j then (A i k : R) else 0

theorem evolution_eq_cast (R : Type*) [CommRing R] {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (i j k) : evolution R A i j k = (evolution ℤ A i j k : R) := by
  simp only [evolution, apply_ite (Int.cast : ℤ → R), Int.cast_zero, Int.cast_id]

/-- The products `x_i y_i` give a decomposition of the evolution algebra of length `d`. -/
def evolutionDecomposition (R : Type*) [CommRing R] {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) :
    Decomposition (evolution R A) d where
  a t := Pi.single t 1
  b t := Pi.single t 1
  c t k := (A t k : R)
  coefficients i j k := by
    classical
    simp only [evolution, Pi.single_apply]
    by_cases h : i = j
    · subst h
      simp
    · simp only [h, ite_false]
      refine (Finset.sum_eq_zero fun t _ => ?_).symm
      by_cases hi : i = t
      · subst hi
        simp [Ne.symm h]
      · simp [hi]

/-- Over every field, the multiplicative complexity of the evolution algebra of a `d × d` integer
matrix is at most `d`. -/
theorem multiplicativeComplexity_evolution_le (R : Type*) [CommRing R] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℤ) :
    StraightLine.multiplicativeComplexity (evolution R A).bilinearPolynomial ≤ d :=
  (StraightLine.multiplicativeComplexity_bilinearPolynomial_le _).trans
    (tensorRank_le (evolutionDecomposition R A))

end Tensor

end OpenTanuki
