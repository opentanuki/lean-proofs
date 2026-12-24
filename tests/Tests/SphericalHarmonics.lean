import OpenTanuki.RepresentationTheory.SphericalHarmonics

/-! Checks of the sphere mean, the weights of the solid harmonics, and the Gaunt tensor against
values computed independently: exact monomial integrals over the unit sphere,
`(a-1)!! (b-1)!! (c-1)!! / (a+b+c+1)!!` for the mean of `x^a y^b z^c` (`check_gaunt.py` in the
agent's scratch directory). -/

namespace OpenTanuki.Tests.SphericalHarmonics

open OpenTanuki OpenTanuki.RepresentationTheory OpenTanuki.RepresentationTheory.SO3Rep
open MvPolynomial

/-- The mean of `x²` over the unit sphere is `1/3`. -/
example : sphereMean (K := ℚ) 2 (X 0 ^ 2) = 1 / 3 := by
  rw [sphereMean_apply]
  simp [laplacian_apply, Fin.sum_univ_three, pderiv_X, Nat.factorial, ← constantCoeff_eq]
  norm_num

/-- The mean of `x² y²` over the unit sphere is `1/15`. -/
example : sphereMean (K := ℚ) 4 (X 0 ^ 2 * X 1 ^ 2) = 1 / 15 := by
  rw [sphereMean_apply, show 4 / 2 = 2 from rfl, pow_two, Module.End.mul_apply]
  simp [laplacian_apply, Fin.sum_univ_three, pderiv_X, Nat.factorial, Pi.single_apply,
    ← constantCoeff_eq, map_ofNat]
  norm_num

/-- The mean of `z⁴` over the unit sphere is `1/5`. -/
example : sphereMean (K := ℚ) 4 (X 2 ^ 4) = 1 / 5 := by
  rw [sphereMean_apply, show 4 / 2 = 2 from rfl, pow_two, Module.End.mul_apply]
  simp [laplacian_apply, Fin.sum_univ_three, pderiv_X, Nat.factorial, Pi.single_apply,
    ← constantCoeff_eq, map_ofNat]
  norm_num

/-- The mean of `x y z` over the unit sphere is zero (odd degree). -/
example : sphereMean (K := ℚ) 3 (X 0 * X 1 * X 2) = 0 :=
  sphereMean_of_odd (((isHomogeneous_X ℚ 0).mul (isHomogeneous_X ℚ 1)).mul (isHomogeneous_X ℚ 2))
    (by decide)

/-- The weights of the solid harmonics of degree two: `4/15, 1/15, 1/5, 1/15, 4/15`. -/
example : (List.finRange 5).map (weight 2) = [4/15, 1/15, 1/5, 1/15, 4/15] := by
  decide +kernel

/-- The weights of the solid harmonics of degree three: `8/35, 4/105, 1/42, 1/7, 1/42, 4/105, 8/35`. -/
example : (List.finRange 7).map (weight 3) = [8/35, 4/105, 1/42, 1/7, 1/42, 4/105, 8/35] := by
  decide +kernel

/-- The weights of the solid harmonics of degree five at orders `0, …, 5`. -/
example : (List.range 6).map (weightOrder 5) =
    [1/11, 1/165, 4/1155, 2/385, 64/3465, 128/693] := by
  decide +kernel

/-- The sphere mean of `z²`, the square of the zonal harmonic of degree one, computed from the
definition of the Gram matrix. -/
example : gram 1 ⟨1, by decide⟩ ⟨1, by decide⟩ = 1 / 3 := by
  have h : solidHarmonic (K := ℚ) 1 ⟨1, by decide⟩ = X 2 := by
    simp [solidHarmonic, cosHarmonic, zonalPoly_one]
  simp only [gram, Matrix.of_apply, h, sphereMean_apply]
  simp [laplacian_apply, Fin.sum_univ_three, pderiv_X, Nat.factorial]
  norm_num

/-- The Gram matrix of degree two is the diagonal matrix of weights. -/
example : gram 2 = Matrix.diagonal ![4/15, 1/15, 1/5, 1/15, 4/15] := by
  rw [gram_eq_diagonal]
  congr 1
  funext i
  fin_cases i <;> decide +kernel

/-- The Gaunt tensor of three vectors vanishes although the cross product is equivariant. -/
example : gaunt 1 1 1 = 0 ∧ clebschGordan 1 1 1 ≠ 0 :=
  ⟨gaunt_of_odd (by decide), (clebschGordan_ne_zero_iff 1 1 1).mpr (by decide)⟩

/-- The real Clebsch–Gordan tensor of `V₂ × V₂ → V₂` has unit Frobenius norm and border rank at
least five. -/
example : ∑ i, ∑ j, ∑ o, realClebschGordan 2 2 2 i j o ^ 2 = 1 ∧
    5 ≤ borderRank (realClebschGordan 2 2 2) :=
  ⟨sum_sq_realClebschGordan (by decide),
    le_trans (by decide) (le_borderRank_realClebschGordan (by decide))⟩

/-- The Gaunt tensor is nonzero for `(2, 2, 2)` and `(3, 2, 1)`, which have even degree sums and
satisfy the triangle condition. -/
example : gaunt 2 2 2 ≠ 0 ∧ gaunt 3 2 1 ≠ 0 :=
  ⟨gaunt_ne_zero (by decide) (by decide), gaunt_ne_zero (by decide) (by decide)⟩

/-- The Fischer pairing of `z³` with itself is `3! = 6`. -/
example : fischer (X 2 ^ 3) (X 2 ^ 3) = 6 := by
  rw [X_pow_eq_monomial, fischer_monomial_left, coeff_monomial]
  simp [monomialFactorial, Fin.prod_univ_three, Nat.factorial]

/-- Hobson's formula for `h = x` and `s = 2` agrees with `∂ₓ (x² + y² + z²)² = 4x (x² + y² + z²)`. -/
example : diffOp (X 0) (radiusSq ^ 2) = 4 * X 0 * radiusSq ∧
    diffOp (X 0) (radiusSq ^ 2) = ((2 ^ 1 * Nat.descFactorial 2 1 : ℕ) : ℚ) •
      (radiusSq ^ (2 - 1) * X 0) := by
  have h1 : diffOp (1 : MvPolynomial (Fin 3) ℚ) = 1 := by rw [← C_1, diffOp_C, one_smul]
  have hX : diffOp (X 0 : MvPolynomial (Fin 3) ℚ) = pderivEnd 0 := by
    simpa [h1] using diffOp_mul_X 1 0
  refine ⟨?_, diffOp_radiusSq_pow (isHomogeneous_X ℚ 0)
    (by simp [laplacian_apply, Fin.sum_univ_three, pderiv_X, Pi.single_apply]) 2⟩
  rw [hX]
  change pderiv 0 (radiusSq ^ 2) = _
  rw [pderiv_pow]
  simp [radiusSq, pderiv_X]
  ring

/-- `Re (x + iy)² (x - iy) = (x² + y²) x`. -/
example : sectoralPair 2 1 = (X 0 ^ 2 + X 1 ^ 2) * X 0 := by
  simp [sectoralPair, cosPoly_succ, sinPoly_succ]
  ring

end OpenTanuki.Tests.SphericalHarmonics
