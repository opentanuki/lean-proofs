import Catalogue.Maps.JpegInverseDiscreteCosineTransform

/-! Checks of the definitions of M001271 and M001272 against the records, with values computed
outside Lean from the records' formulas: `F(0, 0) = 8` for the constant block `f = 1`, the
coefficients `F(4, 4) = 1/8` of the block with a single sample at `(1, 2)`, and `F(0, 4) = 1/8`
and `F(2, 0) = cos(π/8)/(4√2)` of the block with a single sample at `(0, 0)`; the inverse
transform of a single coefficient at `(0, 0)` and at `(4, 4)`; and, at raw row-major indices, one
coefficient of each transform at positions where exchanging the two coordinates, or reducing the
cosine argument modulo `8`, changes the value. -/

namespace Catalogue.Tests.JpegDiscreteCosineTransforms

open Catalogue Real

/-- The image of a standard basis vector is a column of the matrix. -/
theorem mulVecLin_single (M : Matrix (Fin 64) (Fin 64) ℝ) (i o : Fin 64) :
    M.mulVecLin (Pi.single i 1) o = M o i := by
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply]

/-- The entry of the forward transform at `(u, v)` and `(x, y)`. -/
theorem forward_single (u v x y : Fin 8) :
    jpegForwardDiscreteCosineTransform (Pi.single (finProdFinEquiv (x, y)) 1) (finProdFinEquiv (u, v)) =
      1 / 4 * jpegScale u * jpegScale v * cos (((2 * x + 1) * u : ℕ) * π / 16) *
        cos (((2 * y + 1) * v : ℕ) * π / 16) := by
  rw [jpegForwardDiscreteCosineTransform, mulVecLin_single]
  simp only [Matrix.of_apply, Equiv.symm_apply_apply]

/-- The entry of the inverse transform at `(x, y)` and `(u, v)`. -/
theorem inverse_single (u v x y : Fin 8) :
    jpegInverseDiscreteCosineTransform (Pi.single (finProdFinEquiv (u, v)) 1) (finProdFinEquiv (x, y)) =
      1 / 4 * jpegScale u * jpegScale v * cos (((2 * x + 1) * u : ℕ) * π / 16) *
        cos (((2 * y + 1) * v : ℕ) * π / 16) := by
  rw [jpegInverseDiscreteCosineTransform, mulVecLin_single]
  simp only [Matrix.of_apply, Equiv.symm_apply_apply]

/-- `C(0) = 1/√2`. -/
theorem scale_zero : jpegScale 0 = 1 / √2 := by simp [jpegScale]

/-- `C(2) = 1`. -/
theorem scale_two : jpegScale 2 = 1 := by simp [jpegScale]

/-- `C(4) = 1`. -/
theorem scale_four : jpegScale 4 = 1 := by simp [jpegScale]

/-- `(1/√2)^2 = 1/2`. -/
theorem inv_sqrt_two_sq : 1 / √2 * (1 / √2) = 1 / 2 := by
  rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]

/-- `cos(3π/4) = -√2/2`. -/
theorem cos_three_quarter : cos (((2 * 1 + 1) * 4 : ℕ) * π / 16) = -(√2 / 2) := by
  rw [show (((2 * 1 + 1) * 4 : ℕ) : ℝ) * π / 16 = π - π / 4 by push_cast; ring, cos_pi_sub,
    cos_pi_div_four]

/-- `cos(5π/4) = -√2/2`. -/
theorem cos_five_quarter : cos (((2 * 2 + 1) * 4 : ℕ) * π / 16) = -(√2 / 2) := by
  rw [show (((2 * 2 + 1) * 4 : ℕ) : ℝ) * π / 16 = π / 4 + π by push_cast; ring, cos_add_pi,
    cos_pi_div_four]

/-- `cos(π/4) = √2/2`. -/
theorem cos_quarter : cos (((2 * 0 + 1) * 4 : ℕ) * π / 16) = √2 / 2 := by
  rw [show (((2 * 0 + 1) * 4 : ℕ) : ℝ) * π / 16 = π / 4 by push_cast; ring, cos_pi_div_four]

/-- `cos(π/8) = √(2 + √2)/2`. -/
theorem cos_eighth : cos (((2 * 0 + 1) * 2 : ℕ) * π / 16) = √(2 + √2) / 2 := by
  rw [show (((2 * 0 + 1) * 2 : ℕ) : ℝ) * π / 16 = π / 8 by push_cast; ring, cos_pi_div_eight]

/-- The cosines of frequency `0` are `1`. -/
theorem cos_zero' (x : Fin 8) : cos (((2 * x + 1) * (0 : Fin 8) : ℕ) * π / 16) = 1 := by
  simp

/-- `F(0, 0) = (1/4)(1/2) ∑ x, ∑ y, 1 = 8` for the constant block `f = 1`. -/
example : jpegForwardDiscreteCosineTransform (fun _ => 1) (finProdFinEquiv ((0, 0) : Fin 8 × Fin 8)) = 8 := by
  simp only [jpegForwardDiscreteCosineTransform, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Equiv.symm_apply_apply, mul_one]
  simp only [Fin.val_zero, mul_zero, Nat.cast_zero, zero_mul, zero_div, Real.cos_zero, mul_one,
    scale_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_assoc (1 / 4 : ℝ), inv_sqrt_two_sq]
  norm_num

/-- `F(4, 4) = (1/4) cos(3π/4) cos(5π/4) = 1/8` for the block with a single sample at `(1, 2)`. -/
example : jpegForwardDiscreteCosineTransform (Pi.single (finProdFinEquiv ((1, 2) : Fin 8 × Fin 8)) 1)
    (finProdFinEquiv ((4, 4) : Fin 8 × Fin 8)) = 1 / 8 := by
  rw [forward_single, scale_four]
  simp only [Fin.val_one, Fin.val_two, show ((4 : Fin 8) : ℕ) = 4 from rfl, cos_three_quarter,
    cos_five_quarter]
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

/-- `F(0, 4) = (1/4)(1/√2) cos(π/4) = 1/8` for the block with a single sample at `(0, 0)`. -/
example : jpegForwardDiscreteCosineTransform (Pi.single (finProdFinEquiv ((0, 0) : Fin 8 × Fin 8)) 1)
    (finProdFinEquiv ((0, 4) : Fin 8 × Fin 8)) = 1 / 8 := by
  rw [forward_single, scale_zero, scale_four, cos_zero']
  simp only [Fin.val_zero, show ((4 : Fin 8) : ℕ) = 4 from rfl, cos_quarter]
  field_simp
  norm_num

/-- `F(2, 0) = (1/4)(1/√2) cos(π/8)` for the block with a single sample at `(0, 0)`. -/
example : jpegForwardDiscreteCosineTransform (Pi.single (finProdFinEquiv ((0, 0) : Fin 8 × Fin 8)) 1)
    (finProdFinEquiv ((2, 0) : Fin 8 × Fin 8)) = 1 / 4 * (1 / √2) * (√(2 + √2) / 2) := by
  rw [forward_single, scale_zero, scale_two, cos_zero']
  simp only [Fin.val_zero, Fin.val_two, cos_eighth]
  ring

/-- The inverse transform of a single coefficient at `(0, 0)` is the constant block `1/8`. -/
example (x y : Fin 8) : jpegInverseDiscreteCosineTransform (Pi.single (finProdFinEquiv ((0, 0) : Fin 8 × Fin 8)) 1)
    (finProdFinEquiv (x, y)) = 1 / 8 := by
  rw [inverse_single, scale_zero, cos_zero', cos_zero', mul_one, mul_one, mul_assoc (1 / 4 : ℝ),
    inv_sqrt_two_sq]
  norm_num

/-- `f(1, 2) = (1/4) cos(3π/4) cos(5π/4) = 1/8` for a single coefficient at `(4, 4)`. -/
example : jpegInverseDiscreteCosineTransform (Pi.single (finProdFinEquiv ((4, 4) : Fin 8 × Fin 8)) 1)
    (finProdFinEquiv ((1, 2) : Fin 8 × Fin 8)) = 1 / 8 := by
  rw [inverse_single, scale_four]
  simp only [Fin.val_one, Fin.val_two, show ((4 : Fin 8) : ℕ) = 4 from rfl, cos_three_quarter,
    cos_five_quarter]
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

/-- `cos(7π/8) = -√(2 + √2)/2`. -/
theorem cos_seven_eighth : cos (((2 * 3 + 1) * 2 : ℕ) * π / 16) = -(√(2 + √2) / 2) := by
  rw [show (((2 * 3 + 1) * 2 : ℕ) : ℝ) * π / 16 = π - π / 8 by push_cast; ring, cos_pi_sub,
    cos_pi_div_eight]

/-- At raw indices: the input with a single sample at the index `8 = 8 · 1 + 0`, the sample
`(x, y) = (1, 0)`, has the coefficient `F(4, 0) = (1/4)(1/√2) cos(12π/16) = -1/8` at the index
`32 = 8 · 4 + 0`. Exchanging `x` and `y`, or `u` and `v`, gives `1/8`, and so does reducing
`(2x + 1)u = 12` modulo `8`. -/
example : jpegForwardDiscreteCosineTransform (Pi.single 8 1) 32 = -(1 / 8) := by
  rw [show (8 : Fin 64) = finProdFinEquiv ((1, 0) : Fin 8 × Fin 8) by decide,
    show (32 : Fin 64) = finProdFinEquiv ((4, 0) : Fin 8 × Fin 8) by decide, forward_single,
    scale_four, scale_zero, cos_zero']
  simp only [Fin.val_one, show ((4 : Fin 8) : ℕ) = 4 from rfl, cos_three_quarter]
  field_simp
  norm_num

/-- At raw indices: the inverse transform of a single coefficient at the index `2 = 8 · 0 + 2`,
the coefficient `(u, v) = (0, 2)`, has the sample
`f(0, 3) = (1/4)(1/√2) cos(14π/16) = -(1/4)(1/√2) cos(π/8)` at the index `3 = 8 · 0 + 3`.
Exchanging `x` and `y`, or `u` and `v`, changes the sign, and reducing `(2y + 1)v = 14` modulo `8`
gives `cos(6π/16)` instead. -/
example : jpegInverseDiscreteCosineTransform (Pi.single 2 1) 3 =
    1 / 4 * (1 / √2) * -(√(2 + √2) / 2) := by
  rw [show (2 : Fin 64) = finProdFinEquiv ((0, 2) : Fin 8 × Fin 8) by decide,
    show (3 : Fin 64) = finProdFinEquiv ((0, 3) : Fin 8 × Fin 8) by decide, inverse_single,
    scale_zero, scale_two, cos_zero']
  simp only [Fin.val_two, show ((3 : Fin 8) : ℕ) = 3 from rfl, cos_seven_eighth]
  ring

end Catalogue.Tests.JpegDiscreteCosineTransforms
