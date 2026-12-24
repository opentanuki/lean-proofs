import Catalogue.QuadraticFields
import Catalogue.QuadraticOrders
import Catalogue.GaussianIntegers
import Catalogue.CyclotomicFields
import Catalogue.CyclotomicIntegerRings
import Catalogue.NumberFields
import Catalogue.CubicFieldDiscriminantMinus23
import Catalogue.CubicFieldDiscriminant49
import Catalogue.NumberFieldExtensions
import OpenTanuki.FieldTheory.MultiquadraticFast
import OpenTanuki.FieldTheory.CyclotomicFast

/-! Checks of the definitions of the records O000957 (Quadratic fields), M003103 (Quadratic field
conjugation), O000958 (Quadratic orders), M003104 (Quadratic order conjugation), O000959 (Gaussian
integers), O000960 (Cyclotomic fields), M003105 (Cyclotomic Galois automorphism), M003106
(Cyclotomic complex conjugation), O000961 (Rings of cyclotomic integers), O000962 (Number fields),
O000963 and O000964 (the cubic fields of discriminants -23 and 49), and O000965 (Extensions of
number fields). The expected values were computed outside Lean from the records' formulas:
`(1 + √5)^2 = 6 + 2√5` and the conjugate `3 - 2√5` of `3 + 2√5`; `ω^2 = ω - 5` and `ω̄ = 1 - ω` in
`𝒪_{-19}`, and `(1 + √-5)(1 - √-5) = 6` in `𝒪_{-20}`; `(2 + i)(2 - i) = 5`; in `ℚ(ζ_5)`, where
`ζ^4 = -1 - ζ - ζ^2 - ζ^3`, the images `σ_2(ζ^3) = ζ^6 = ζ` and `ζ̄ = ζ^4`; `ζ_3^2 = -1 - ζ_3`;
`θ^3 = θ^2 - 1` and `θ^3 = θ^2 + 2θ - 1` in the two cubic fields; and `θ^2 = 2` in `ℚ(√2)/ℚ`. -/

namespace Catalogue.Tests.NumberFieldsAndOrders

open Catalogue OpenTanuki OpenTanuki.FieldTheory Module Polynomial

/-! The quadratic field `ℚ(√5)`, with elements given as lists of terms `(i, c)` for `c √5^i`. -/

/-- `(1 + √5)^2 = 6 + 2√5`. -/
example : (MultiQuadFast.ofTerms ![(5 : ℚ)] [(0, 1), (1, 1)] : QuadraticFields 5) *
    MultiQuadFast.ofTerms ![(5 : ℚ)] [(0, 1), (1, 1)] = MultiQuadFast.ofTerms ![(5 : ℚ)] [(0, 6), (1, 2)] := by
  rw [← MultiQuadFast.ofTerms_mul]
  exact MultiQuadFast.ofTerms_eq_of_beq (by decide +kernel)

/-- The conjugate of `3 + 2√5` is `3 - 2√5`. -/
example : quadraticFieldConjugation 5 ((3 : ℚ) • QuadraticFields.basis 5 0 + (2 : ℚ) • QuadraticFields.basis 5 1) =
    (3 : ℚ) • QuadraticFields.basis 5 0 - (2 : ℚ) • QuadraticFields.basis 5 1 := by
  funext k
  rw [quadraticFieldConjugation, AlgEquiv.toLinearMap_apply, MultiQuadModel.flipRoot_apply]
  fin_cases k <;> simp [QuadraticFields.basis, StructAlg.basis_apply]

/-! The quadratic orders `𝒪_{-19}` and `𝒪_{-20} = ℤ[√-5]`. -/

/-- In `𝒪_{-19}` the generator satisfies `ω^2 = ω - 5`. -/
example : QuadraticOrders.basis (-19) 1 * QuadraticOrders.basis (-19) 1 =
    QuadraticOrders.basis (-19) 1 - 5 * QuadraticOrders.basis (-19) 0 := by
  ext <;> simp [QuadraticOrders.basis, QuadraticAlgebra.basis] <;> decide

/-- In `𝒪_{-19}` the conjugate of `ω` is `1 - ω`. -/
example : quadraticOrderConjugation (-19) (QuadraticOrders.basis (-19) 1) =
    QuadraticOrders.basis (-19) 0 - QuadraticOrders.basis (-19) 1 := by
  ext <;> simp [quadraticOrderConjugation, QuadraticOrders.basis, QuadraticAlgebra.basis] <;> decide

/-- In `ℤ[√-5]` the two factorizations `2 · 3 = (1 + √-5)(1 - √-5)` of `6` agree. -/
example : (QuadraticOrders.basis (-20) 0 + QuadraticOrders.basis (-20) 1) *
    (QuadraticOrders.basis (-20) 0 - QuadraticOrders.basis (-20) 1) = 6 := by
  ext <;> simp [QuadraticOrders.basis, QuadraticAlgebra.basis] <;> decide

/-! The Gaussian integers. -/

theorem i_sq : AdjoinRoot.root (X ^ 2 + 1 : Polynomial ℤ) ^ 2 = -1 := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 + 1 : Polynomial ℤ)
  simp only [eval₂_add, eval₂_X_pow, eval₂_one] at h
  linear_combination h

/-- `(2 + i)(2 - i) = 5`. -/
example : (2 * GaussianIntegers.basis 0 + GaussianIntegers.basis 1) *
    (2 * GaussianIntegers.basis 0 - GaussianIntegers.basis 1) = 5 * GaussianIntegers.basis 0 := by
  simp only [GaussianIntegers.basis, ComplexNumbers.basis, monicQuotientBasis_apply, Fin.val_zero,
    Fin.val_one, pow_zero, pow_one]
  linear_combination -i_sq

/-! The cyclotomic field `ℚ(ζ_5)`. -/

theorem totient_five : Nat.totient 5 = 4 := by
  rw [Nat.totient_prime Nat.prime_five]

theorem cyc_basis (i : Fin (Nat.totient 5)) : CyclotomicFields.basis 5 i = CycModel.root 5 ^ (i : ℕ) :=
  (CycModel.powerBasis 5).basis_eq_pow i

/-- The Galois automorphism `σ_2` sends `ζ^3` to `ζ^6 = ζ`. -/
example : cyclotomicGaloisAutomorphism 5 2 (CyclotomicFields.basis 5 ⟨3, by rw [totient_five]; norm_num⟩) =
    CyclotomicFields.basis 5 ⟨1, by rw [totient_five]; norm_num⟩ := by
  rw [cyclotomicGaloisAutomorphism, Basis.constr_basis, cyc_basis]
  rw [show (2 : ℤ) * ((3 : ℕ) : ℤ) = ((6 : ℕ) : ℤ) by norm_num, zpow_natCast,
    ← CycFast.ofInts_zetaPow, ← CycFast.ofInts_zetaPow]
  exact CycFast.ofInts_eq_of_beq (by decide +kernel)

/-- Complex conjugation sends `ζ` to `ζ^4 = -1 - ζ - ζ^2 - ζ^3`. -/
example : cyclotomicComplexConjugation 5 (CycModel.ofInts 5 [0, 1]) = CycModel.ofInts 5 [-1, -1, -1, -1] := by
  change CycModel.conjugate (CycModel.ofInts 5 [0, 1]) = _
  rw [← CycFast.ofInts_conj]
  exact CycFast.ofInts_eq_of_beq (by decide +kernel)

/-! The ring of cyclotomic integers `ℤ[ζ_3]`. -/

theorem zeta3_sq : AdjoinRoot.root (cyclotomic 3 ℤ) ^ 2 = -AdjoinRoot.root (cyclotomic 3 ℤ) - 1 := by
  have h : (X ^ 2 + X + 1 : Polynomial ℤ).eval₂ (AdjoinRoot.of (cyclotomic 3 ℤ))
      (AdjoinRoot.root (cyclotomic 3 ℤ)) = 0 := by
    rw [← cyclotomic_three ℤ]
    exact AdjoinRoot.eval₂_root _
  simp only [eval₂_add, eval₂_X_pow, eval₂_X, eval₂_one] at h
  linear_combination h

/-- In `ℤ[ζ_3]` the square of `ζ_3` is `-1 - ζ_3`. -/
example : CyclotomicIntegerRings.basis 3 ⟨1, by decide⟩ * CyclotomicIntegerRings.basis 3 ⟨1, by decide⟩ =
    -CyclotomicIntegerRings.basis 3 ⟨0, by decide⟩ - CyclotomicIntegerRings.basis 3 ⟨1, by decide⟩ := by
  simp only [CyclotomicIntegerRings.basis, monicQuotientBasis_apply, pow_zero, pow_one]
  linear_combination zeta3_sq

/-! Number fields: the cubic fields and the extension `ℚ(√2)/ℚ`. -/

theorem theta23 : AdjoinRoot.root (X ^ 3 - X ^ 2 + 1 : Polynomial ℚ) ^ 3 =
    AdjoinRoot.root (X ^ 3 - X ^ 2 + 1 : Polynomial ℚ) ^ 2 - 1 := by
  have h := AdjoinRoot.eval₂_root (X ^ 3 - X ^ 2 + 1 : Polynomial ℚ)
  simp only [eval₂_add, eval₂_sub, eval₂_X_pow, eval₂_one] at h
  linear_combination h

/-- In the cubic field of discriminant `-23`, `θ · θ^2 = θ^2 - 1`. -/
example : CubicFieldDiscriminantMinus23.basis 1 * CubicFieldDiscriminantMinus23.basis 2 =
    CubicFieldDiscriminantMinus23.basis 2 - CubicFieldDiscriminantMinus23.basis 0 := by
  simp only [CubicFieldDiscriminantMinus23.basis, monicQuotientBasis_apply]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
  linear_combination theta23

theorem theta49 : AdjoinRoot.root (X ^ 3 - X ^ 2 - 2 * X + 1 : Polynomial ℚ) ^ 3 =
    AdjoinRoot.root (X ^ 3 - X ^ 2 - 2 * X + 1 : Polynomial ℚ) ^ 2 +
      2 * AdjoinRoot.root (X ^ 3 - X ^ 2 - 2 * X + 1 : Polynomial ℚ) - 1 := by
  have h := AdjoinRoot.eval₂_root (X ^ 3 - X ^ 2 - 2 * X + 1 : Polynomial ℚ)
  simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_X_pow, eval₂_X, eval₂_one, eval₂_ofNat] at h
  linear_combination h

/-- In the cubic field of discriminant `49`, `θ · θ^2 = θ^2 + 2θ - 1`. -/
example : CubicFieldDiscriminant49.basis 1 * CubicFieldDiscriminant49.basis 2 =
    CubicFieldDiscriminant49.basis 2 + 2 * CubicFieldDiscriminant49.basis 1 -
      CubicFieldDiscriminant49.basis 0 := by
  simp only [CubicFieldDiscriminant49.basis, monicQuotientBasis_apply]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
  linear_combination theta49

/-- The number field `ℚ(√2) = ℚ[x]/(x^2 - 2)`, as a number field and as an extension of `ℚ`. -/
noncomputable abbrev g : Polynomial ℚ := X ^ 2 - C 2

theorem g_degree : g.degree ≤ 2 := by
  unfold g
  compute_degree!

theorem g_coeff : g.coeff 2 = 1 := by
  simp [g, coeff_X_pow]

theorem sqrt2_sq : AdjoinRoot.root g ^ 2 = 2 := by
  have h := AdjoinRoot.eval₂_root g
  simp only [g, eval₂_sub, eval₂_X_pow, eval₂_C] at h
  have e : (AdjoinRoot.of g) 2 = 2 := map_ofNat _ 2
  rw [e] at h
  linear_combination h

example : NumberFields.basis 2 g g_degree g_coeff 1 * NumberFields.basis 2 g g_degree g_coeff 1 =
    2 * NumberFields.basis 2 g g_degree g_coeff 0 := by
  simp only [NumberFields.basis, monicQuotientBasis_apply, Fin.val_zero, Fin.val_one, pow_zero,
    pow_one, mul_one]
  linear_combination sqrt2_sq

example : NumberFieldExtensions.basis 2 ℚ g g_degree g_coeff 1 *
    NumberFieldExtensions.basis 2 ℚ g g_degree g_coeff 1 =
      2 * NumberFieldExtensions.basis 2 ℚ g g_degree g_coeff 0 := by
  simp only [NumberFieldExtensions.basis, monicQuotientBasis_apply, Fin.val_zero, Fin.val_one,
    pow_zero, pow_one, mul_one]
  linear_combination sqrt2_sq

end Catalogue.Tests.NumberFieldsAndOrders
