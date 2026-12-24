import Catalogue.Biquaternions
import Catalogue.Properties.Quaternions
import Catalogue.Properties.ComplexNumbers
import Mathlib.RingTheory.SimpleRing.Matrix

/-! The properties of the biquaternions `ℍ[ℂ_R]` that the record O000311 asserts, where
`ℂ_R = R[h]/(h^2 + 1)` are the complex numbers over `R`.

* The biquaternions are a ring, so they are unital, associative, and alternative over every
  commutative ring (`isUnital`, `isAssociative`, `isAlternative`).
* Since `R → ℂ_R` is injective, `2 ≠ 0` in `R` gives `2 ≠ 0` in `ℂ_R`, so the biquaternions, the
  quaternions over `ℂ_R`, are not commutative when `2 ≠ 0` (`not_isCommutative`) and commutative
  when `2 = 0` (`isCommutative_of_two_eq_zero`).
* `(1 + hi)(1 - hi) = 1 - h^2 i^2 = 0` (`zero_divisors`), so they are not a division algebra over
  any commutative ring (`not_isDivisionAlgebra`).
* Over a commutative ring `S` with an element `h` with `h^2 = -1` and with `2` invertible, the
  quaternions over `S` are isomorphic to the `2 × 2` matrices over `S` by
  `a + bi + cj + dk ↦ [[a + bh, c + dh], [-c + dh, a - bh]]` (`quaternionMatrixEquiv`). Over a
  formally real field `F`, such as the real numbers, `ℂ_F` is a field, so the biquaternions are
  isomorphic to the simple ring of `2 × 2` matrices over a field and are simple (`isSimple`). -/

namespace Catalogue

open OpenTanuki Properties Quaternion Polynomial

namespace Biquaternions

/-- The polynomial `X ^ 2 + 1` has degree at most `2`. -/
private theorem hdeg (R : Type*) [CommRing R] : (X ^ 2 + 1 : R[X]).degree ≤ 2 := by
  compute_degree!

/-- The polynomial `X ^ 2 + 1` has coefficient `1` at `X^2`. -/
private theorem hcoeff (R : Type*) [CommRing R] : (X ^ 2 + 1 : R[X]).coeff 2 = 1 := by
  simp [coeff_one]

/-- The biquaternions are unital, with identity `1`, over every commutative ring. -/
theorem isUnital (R : Type*) [CommRing R] : Properties.IsUnital (Biquaternions R) :=
  ⟨⟨1, fun x => ⟨one_mul x, mul_one x⟩⟩⟩

/-- The biquaternions are associative over every commutative ring. -/
theorem isAssociative (R : Type*) [CommRing R] : Properties.IsAssociative (Biquaternions R) :=
  isAssociative_iff.2 mul_assoc

/-- The biquaternions are alternative over every commutative ring. -/
theorem isAlternative (R : Type*) [CommRing R] : Properties.IsAlternative (Biquaternions R) :=
  (isAssociative R).isAlternative

/-- The biquaternions are not commutative over a commutative ring in which `2 ≠ 0`. -/
theorem not_isCommutative {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) :
    ¬Properties.IsCommutative (Biquaternions R) := by
  refine Quaternions.not_isCommutative fun h => h2 ?_
  rw [← map_ofNat (AdjoinRoot.of (X ^ 2 + 1 : R[X])) 2] at h
  exact AdjoinRootTwo.of_injective (hdeg R) (hcoeff R) (h.trans (map_zero _).symm)

/-- The biquaternions are commutative over a commutative ring in which `2 = 0`. -/
theorem isCommutative_of_two_eq_zero {R : Type*} [CommRing R] (h2 : (2 : R) = 0) :
    Properties.IsCommutative (Biquaternions R) :=
  Quaternions.isCommutative_of_two_eq_zero (by
    rw [← map_ofNat (AdjoinRoot.of (X ^ 2 + 1 : R[X])) 2, h2, map_zero])

/-- In the biquaternions over a commutative ring, `(1 + hi)(1 - hi) = 0`. -/
theorem zero_divisors (R : Type*) [CommRing R] :
    (⟨1, AdjoinRoot.root (X ^ 2 + 1 : R[X]), 0, 0⟩ : Biquaternions R) *
      ⟨1, -AdjoinRoot.root (X ^ 2 + 1 : R[X]), 0, 0⟩ = 0 := by
  have hh := ComplexNumbers.root_mul_root R
  rw [map_neg, map_one] at hh
  ext <;> simp
  linear_combination hh

/-- The biquaternions are not a division algebra over any commutative ring, in particular over the
real numbers. -/
theorem not_isDivisionAlgebra (R : Type*) [CommRing R] :
    ¬Properties.IsDivisionAlgebra (Biquaternions R) := by
  intro h
  have : Nontrivial (Biquaternions R) := h.1
  have : Nontrivial (ComplexNumbers R) := Module.nontrivial (ComplexNumbers R) (Biquaternions R)
  refine not_isDivisionAlgebra_of_mul_eq_zero (fun h0 => ?_) (fun h0 => ?_) (zero_divisors R) h
  · exact one_ne_zero (congrArg QuaternionAlgebra.re h0)
  · exact one_ne_zero (congrArg QuaternionAlgebra.re h0)

/-- For an element `h` of a commutative ring `S` with `h^2 = -1`, the ring homomorphism
`a + bi + cj + dk ↦ [[a + bh, c + dh], [-c + dh, a - bh]]` from the quaternions over `S` to the
`2 × 2` matrices over `S`. -/
def quaternionToMatrix {S : Type*} [CommRing S] (h : S) (hh : h * h = -1) :
    ℍ[S] →+* Matrix (Fin 2) (Fin 2) S where
  toFun x := !![x.re + x.imI * h, x.imJ + x.imK * h; -x.imJ + x.imK * h, x.re - x.imI * h]
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (-x.imI * y.imI - x.imK * y.imK) * hh
    · linear_combination (-x.imI * y.imK + x.imK * y.imI) * hh
    · linear_combination (x.imI * y.imK - x.imK * y.imI) * hh
    · linear_combination (-x.imI * y.imI - x.imK * y.imK) * hh
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

/-- For elements `h` and `c` of a commutative ring `S` with `h^2 = -1` and `2c = 1`, the quaternions
over `S` are isomorphic to the `2 × 2` matrices over `S` by `quaternionToMatrix`. -/
def quaternionMatrixEquiv {S : Type*} [CommRing S] (h c : S) (hh : h * h = -1)
    (hc : c * 2 = 1) : ℍ[S] ≃+* Matrix (Fin 2) (Fin 2) S :=
  { quaternionToMatrix h hh with
    invFun M := ⟨c * (M 0 0 + M 1 1), -c * h * (M 0 0 - M 1 1), c * (M 0 1 - M 1 0),
      -c * h * (M 0 1 + M 1 0)⟩
    left_inv x := by
      ext <;> simp [quaternionToMatrix]
      · linear_combination x.re * hc
      · linear_combination (-2 * x.imI * c) * hh + x.imI * hc
      · linear_combination x.imJ * hc
      · linear_combination (-2 * x.imK * c) * hh + x.imK * hc
    right_inv M := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [quaternionToMatrix]
      · linear_combination (-c * M 0 0 + c * M 1 1) * hh + M 0 0 * hc
      · linear_combination (-c * M 0 1 - c * M 1 0) * hh + M 0 1 * hc
      · linear_combination (-c * M 0 1 - c * M 1 0) * hh + M 1 0 * hc
      · linear_combination (c * M 0 0 - c * M 1 1) * hh + M 1 1 * hc }

/-- Over a formally real field `F`, such as the real numbers, the biquaternions are simple. -/
theorem isSimple (F : Type*) [Field F] [IsFormallyReal F] :
    Properties.IsSimple (Biquaternions F) := by
  have h2 : (2 : F) ≠ 0 := fun h => one_ne_zero (eq_zero_of_sum_sq_eq_zero (ι := Fin 2)
    (a := fun _ => (1 : F)) (by simp only [one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat]; exact h) 0)
  have hh := ComplexNumbers.root_mul_root F
  rw [map_neg, map_one] at hh
  have hc : AdjoinRoot.of (X ^ 2 + 1 : F[X]) 2⁻¹ * 2 = 1 := by
    rw [← map_ofNat (AdjoinRoot.of (X ^ 2 + 1 : F[X])) 2, ← map_mul, inv_mul_cancel₀ h2, map_one]
  have : IsSimpleRing (ComplexNumbers F) :=
    (isSimpleRing_iff_isField (ComplexNumbers F)).2 (ComplexNumbers.isField F)
  rw [isSimple_congr (quaternionMatrixEquiv _ _ hh hc)]
  exact IsSimpleRing.matrix (Fin 2) (ComplexNumbers F)

end Biquaternions

end Catalogue
