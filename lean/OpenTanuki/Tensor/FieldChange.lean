import OpenTanuki.Tensor.Sum
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Algebra.Defs

/-! Change of coefficient field and scaling. A decomposition over a field `K` maps to a
decomposition over every extension `L` of `K`, so the rank over `L` of a tensor with coefficients
in `K` is at most its rank over `K`. For an integer tensor, write `R_ℚ`, `R_ℝ`, and `R_ℂ` for the
ranks of its casts to the rationals, the reals, and the complex numbers. Then
`R_ℂ ≤ R_ℝ ≤ R_ℚ`, so a lower bound over the complex numbers holds over the reals and the
rationals, and an integer decomposition bounds all three from above. Casting commutes with direct
sums. Multiplying a tensor by a unit of the coefficient ring, such as a nonzero element of a field,
does not change its rank. -/

namespace OpenTanuki

variable {m n k m' n' k' r : ℕ}

/-! Change of field. -/

/-- Let `K → L` be an algebra over a commutative ring, for example a field extension. Then the
rank over `L` of the image of a tensor `T` over `K` is at most the rank of `T` over `K`. -/
theorem tensorRank_algebraMap_le (K L : Type*) [CommRing K] [CommRing L] [Algebra K L]
    (T : Tensor m n k K) :
    tensorRank (fun i j o => algebraMap K L (T i j o)) ≤ tensorRank T :=
  tensorRank_map_le (algebraMap K L) T

/-- The rank over a field `F` of characteristic zero of a rational tensor `T` is at most the rank
of `T` over the rationals. -/
theorem tensorRank_ratCast_le (F : Type*) [Field F] [CharZero F] (T : Tensor m n k ℚ) :
    tensorRank (fun i j o => (T i j o : F)) ≤ tensorRank T :=
  tensorRank_map_le (Rat.castHom F) T

/-- The complex rank of a real tensor `T` is at most its real rank. -/
theorem tensorRank_ofReal_le (T : Tensor m n k ℝ) :
    tensorRank (fun i j o => (T i j o : ℂ)) ≤ tensorRank T :=
  tensorRank_map_le Complex.ofRealHom T

/-- The rank over a commutative ring `R` of the cast of an integer tensor `T` is at most the rank
of `T` over the integers. -/
theorem tensorRank_intCast_le (R : Type*) [CommRing R] (T : Tensor m n k ℤ) :
    tensorRank (fun i j o => (T i j o : R)) ≤ tensorRank T :=
  tensorRank_map_le (Int.castRingHom R) T

/-- An integer decomposition of length `r` of an integer tensor `T` bounds the rank of the cast of
`T` to every commutative ring by `r`. -/
theorem tensorRank_intCast_le_of_decomposition (R : Type*) [CommRing R] {T : Tensor m n k ℤ}
    (d : Decomposition T r) : tensorRank (fun i j o => (T i j o : R)) ≤ r :=
  tensorRank_le (d.map (Int.castRingHom R))

/-- For an integer tensor `T` and a field `F` of characteristic zero, the rank of the cast of `T`
to `F` is at most the rank of its cast to the rationals. -/
theorem tensorRank_intCast_le_rat (F : Type*) [Field F] [CharZero F] (T : Tensor m n k ℤ) :
    tensorRank (fun i j o => (T i j o : F)) ≤ tensorRank (fun i j o => (T i j o : ℚ)) := by
  have h := tensorRank_ratCast_le F (fun i j o => (T i j o : ℚ))
  simpa only [Rat.cast_intCast] using h

/-- For an integer tensor `T`, the real rank of its cast is at most the rational rank. -/
theorem tensorRank_intCast_real_le_rat (T : Tensor m n k ℤ) :
    tensorRank (fun i j o => (T i j o : ℝ)) ≤ tensorRank (fun i j o => (T i j o : ℚ)) :=
  tensorRank_intCast_le_rat ℝ T

/-- For an integer tensor `T`, the complex rank of its cast is at most the real rank. -/
theorem tensorRank_intCast_complex_le_real (T : Tensor m n k ℤ) :
    tensorRank (fun i j o => (T i j o : ℂ)) ≤ tensorRank (fun i j o => (T i j o : ℝ)) := by
  have h := tensorRank_ofReal_le (fun i j o => (T i j o : ℝ))
  simpa only [Complex.ofReal_intCast] using h

/-- Let `T` be an integer tensor whose cast to the complex numbers has rank at least `b`. Then its
cast to the reals has rank at least `b`. -/
theorem le_tensorRank_intCast_real_of_complex {b : ℕ} (T : Tensor m n k ℤ)
    (h : b ≤ tensorRank (fun i j o => (T i j o : ℂ))) :
    b ≤ tensorRank (fun i j o => (T i j o : ℝ)) :=
  h.trans (tensorRank_intCast_complex_le_real T)

/-- Let `T` be an integer tensor whose cast to the complex numbers has rank at least `b`. Then its
cast to the rationals has rank at least `b`. -/
theorem le_tensorRank_intCast_rat_of_complex {b : ℕ} (T : Tensor m n k ℤ)
    (h : b ≤ tensorRank (fun i j o => (T i j o : ℂ))) :
    b ≤ tensorRank (fun i j o => (T i j o : ℚ)) :=
  (le_tensorRank_intCast_real_of_complex T h).trans (tensorRank_intCast_real_le_rat T)

/-- Let `T` be an integer tensor and let `b` and `c` be natural numbers. Suppose that the cast of
`T` to the complex numbers has rank at least `b` and that `T` has an integer decomposition of
length `c`. Then the casts of `T` to the rationals, the reals, and the complex numbers all have
rank at least `b` and at most `c`. -/
theorem tensorRank_intCast_bounds {b c : ℕ} (T : Tensor m n k ℤ)
    (hlow : b ≤ tensorRank (fun i j o => (T i j o : ℂ))) (d : Decomposition T c) :
    (b ≤ tensorRank (fun i j o => (T i j o : ℚ)) ∧ tensorRank (fun i j o => (T i j o : ℚ)) ≤ c) ∧
    (b ≤ tensorRank (fun i j o => (T i j o : ℝ)) ∧ tensorRank (fun i j o => (T i j o : ℝ)) ≤ c) ∧
    (b ≤ tensorRank (fun i j o => (T i j o : ℂ)) ∧ tensorRank (fun i j o => (T i j o : ℂ)) ≤ c) :=
  ⟨⟨le_tensorRank_intCast_rat_of_complex T hlow, tensorRank_intCast_le_of_decomposition ℚ d⟩,
    ⟨le_tensorRank_intCast_real_of_complex T hlow, tensorRank_intCast_le_of_decomposition ℝ d⟩,
    ⟨hlow, tensorRank_intCast_le_of_decomposition ℂ d⟩⟩

/-- Let `T` be an integer tensor with an integer decomposition of length `r` whose cast to the
complex numbers has rank at least `r`. Then its casts to the rationals, the reals, and the complex
numbers all have rank `r`. -/
theorem tensorRank_intCast_eq_of_decomposition (T : Tensor m n k ℤ) (d : Decomposition T r)
    (hlow : r ≤ tensorRank (fun i j o => (T i j o : ℂ))) :
    tensorRank (fun i j o => (T i j o : ℚ)) = r ∧ tensorRank (fun i j o => (T i j o : ℝ)) = r ∧
      tensorRank (fun i j o => (T i j o : ℂ)) = r := by
  obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, ⟨h₅, h₆⟩⟩ := tensorRank_intCast_bounds T hlow d
  omega

/-- A ring homomorphism `f` applied to every coefficient of a direct sum `T ⊕ T'` gives the
direct sum of the images of `T` and `T'`. -/
theorem Tensor.map_directSum {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (T : Tensor m n k R) (T' : Tensor m' n' k' R) :
    (fun i j o => f (T.directSum T' i j o)) =
      Tensor.directSum (fun i j o => f (T i j o) : Tensor m n k S) (fun i j o => f (T' i j o)) := by
  funext i j o
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    induction o using Fin.addCases <;> simp [Tensor.directSum]

/-- The cast of an integer direct sum `T ⊕ T'` to a commutative ring `R` is the direct sum of the
casts of `T` and `T'`. -/
theorem Tensor.intCast_directSum (R : Type*) [CommRing R] (T : Tensor m n k ℤ)
    (T' : Tensor m' n' k' ℤ) :
    (fun i j o => (T.directSum T' i j o : R)) =
      Tensor.directSum (fun i j o => (T i j o : R) : Tensor m n k R)
        (fun i j o => (T' i j o : R)) :=
  Tensor.map_directSum (Int.castRingHom R) T T'

/-! Scaling. -/

/-- Multiplying a tensor `T` by a unit `c` of the coefficient ring does not change its rank. -/
theorem tensorRank_smul_of_isUnit {R : Type*} [CommRing R] {c : R} (hc : IsUnit c)
    (T : Tensor m n k R) : tensorRank (c • T) = tensorRank T := by
  apply le_antisymm (tensorRank_smul_le c T)
  obtain ⟨u, rfl⟩ := hc
  have h := tensorRank_smul_le (↑u⁻¹ : R) ((u : R) • T)
  rwa [smul_smul, Units.inv_mul, one_smul] at h

/-- Multiplying a tensor `T` over a field by a nonzero scalar `c` does not change its rank. -/
theorem tensorRank_smul_eq {F : Type*} [Field F] {c : F} (hc : c ≠ 0) (T : Tensor m n k F) :
    tensorRank (c • T) = tensorRank T :=
  tensorRank_smul_of_isUnit hc.isUnit T

/-- Let `T` be an integer tensor, let `d` be an integer, and let `F` be a field in which `d` is
nonzero. Then the casts of `d • T` and of `T` to `F` have the same rank. -/
theorem tensorRank_intCast_smul (F : Type*) [Field F] {d : ℤ} (hd : (d : F) ≠ 0)
    (T : Tensor m n k ℤ) :
    tensorRank (fun i j o => ((d • T) i j o : F)) = tensorRank (fun i j o => (T i j o : F)) := by
  have e : (fun i j o => ((d • T) i j o : F)) = (d : F) • (fun i j o => (T i j o : F)) := by
    funext i j o
    simp
  rw [e, tensorRank_smul_eq hd]

end OpenTanuki
