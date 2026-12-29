import Catalogue.Maps.JpegForwardDiscreteCosineTransform
import Circuits.Support.Algebraic

/-! The circuit C012650 computes JPEG forward discrete cosine transform. The definition `program`
transcribes
`circuits/jpeg-forward-discrete-cosine-transform-0-products/jpeg-forward-discrete-cosine-transform-0-products.txt`
by indexing the repeated products. Folding an angle through a multiple of π gives the sign and one
of the seven cosine constants. The theorem `correct` identifies the resulting sum with the catalogue
matrix. -/

namespace Circuits.C012650

open Catalogue

private def jpegIndex (u x : Fin 8) : Bool × ℕ :=
  if u.val = 0 then (false, 4) else
    let t := ((2 * x.val + 1) * u.val) % 32
    let r := min t (32 - t)
    (decide (8 < r), min r (16 - r))

private noncomputable def cosine (a : ℕ) : ℝ :=
  Real.cos ((a : ℝ) * Real.pi / 16)

private noncomputable def scaledProduct (i j : ℕ) (x : ℝ) : ℝ :=
  if i = 4 ∧ j = 4 then x / 8 else
    (cosine (min i j) * cosine (max i j) / 4) * x

private noncomputable def signedProduct (p q : Bool × ℕ) (x : ℝ) : ℝ :=
  if p.1 = q.1 then scaledProduct p.2 q.2 x else -scaledProduct p.2 q.2 x

/-- Products are indexed by the input and the sorted pair of folded angle indices.
The angle pair (4, 4) uses the rational scaling by one eighth. -/
noncomputable def program (a : Fin 64 → ℝ) : Fin 64 → ℝ :=
  fun k => ∑ i : Fin 64,
    let uv := (finProdFinEquiv.symm k : Fin 8 × Fin 8)
    let xy := (finProdFinEquiv.symm i : Fin 8 × Fin 8)
    signedProduct (jpegIndex uv.1 xy.1) (jpegIndex uv.2 xy.2) (a i)

private noncomputable def amplitude (p : Bool × ℕ) : ℝ :=
  if p.1 then -cosine p.2 else cosine p.2

private theorem zeroScale : 1 / Real.sqrt 2 = cosine 4 := by
  rw [one_div, Circuits.Algebraic.inv_sqrt_two_eq_cos, cosine]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 4000000 in
private theorem jpegFactor (u x : Fin 8) :
    jpegScale u * Real.cos (((2 * x + 1) * u : ℕ) * Real.pi / 16) =
      amplitude (jpegIndex u x) := by
  fin_cases u <;> fin_cases x
  · change 1 / Real.sqrt 2 * Real.cos (↑(0 : ℕ) * Real.pi / 16) = cosine 4
    simpa using zeroScale
  · change 1 / Real.sqrt 2 * Real.cos (↑(0 : ℕ) * Real.pi / 16) = cosine 4
    simpa using zeroScale
  · change 1 / Real.sqrt 2 * Real.cos (↑(0 : ℕ) * Real.pi / 16) = cosine 4
    simpa using zeroScale
  · change 1 / Real.sqrt 2 * Real.cos (↑(0 : ℕ) * Real.pi / 16) = cosine 4
    simpa using zeroScale
  · change 1 / Real.sqrt 2 * Real.cos (↑(0 : ℕ) * Real.pi / 16) = cosine 4
    simpa using zeroScale
  · change 1 / Real.sqrt 2 * Real.cos (↑(0 : ℕ) * Real.pi / 16) = cosine 4
    simpa using zeroScale
  · change 1 / Real.sqrt 2 * Real.cos (↑(0 : ℕ) * Real.pi / 16) = cosine 4
    simpa using zeroScale
  · change 1 / Real.sqrt 2 * Real.cos (↑(0 : ℕ) * Real.pi / 16) = cosine 4
    simpa using zeroScale
  · change 1 * Real.cos (↑(1 : ℕ) * Real.pi / 16) = cosine 1
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce
      (x := ↑(1 : ℕ) * Real.pi / 16) 0 (by push_cast; ring)]
  · change 1 * Real.cos (↑(3 : ℕ) * Real.pi / 16) = cosine 3
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce
      (x := ↑(3 : ℕ) * Real.pi / 16) 0 (by push_cast; ring)]
  · change 1 * Real.cos (↑(5 : ℕ) * Real.pi / 16) = cosine 5
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce
      (x := ↑(5 : ℕ) * Real.pi / 16) 0 (by push_cast; ring)]
  · change 1 * Real.cos (↑(7 : ℕ) * Real.pi / 16) = cosine 7
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce
      (x := ↑(7 : ℕ) * Real.pi / 16) 0 (by push_cast; ring)]
  · change 1 * Real.cos (↑(9 : ℕ) * Real.pi / 16) = -cosine 7
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce_neg
      (x := ↑(7 : ℕ) * Real.pi / 16) 1 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(11 : ℕ) * Real.pi / 16) = -cosine 5
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce_neg
      (x := ↑(5 : ℕ) * Real.pi / 16) 1 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(13 : ℕ) * Real.pi / 16) = -cosine 3
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce_neg
      (x := ↑(3 : ℕ) * Real.pi / 16) 1 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(15 : ℕ) * Real.pi / 16) = -cosine 1
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce_neg
      (x := ↑(1 : ℕ) * Real.pi / 16) 1 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(2 : ℕ) * Real.pi / 16) = cosine 2
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce
      (x := ↑(2 : ℕ) * Real.pi / 16) 0 (by push_cast; ring)]
  · change 1 * Real.cos (↑(6 : ℕ) * Real.pi / 16) = cosine 6
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce
      (x := ↑(6 : ℕ) * Real.pi / 16) 0 (by push_cast; ring)]
  · change 1 * Real.cos (↑(10 : ℕ) * Real.pi / 16) = -cosine 6
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce_neg
      (x := ↑(6 : ℕ) * Real.pi / 16) 1 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(14 : ℕ) * Real.pi / 16) = -cosine 2
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce_neg
      (x := ↑(2 : ℕ) * Real.pi / 16) 1 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(18 : ℕ) * Real.pi / 16) = -cosine 2
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce
      (x := ↑(2 : ℕ) * Real.pi / 16) 1 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(22 : ℕ) * Real.pi / 16) = -cosine 6
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce
      (x := ↑(6 : ℕ) * Real.pi / 16) 1 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(26 : ℕ) * Real.pi / 16) = cosine 6
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce_neg
      (x := ↑(6 : ℕ) * Real.pi / 16) 2 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(30 : ℕ) * Real.pi / 16) = cosine 2
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce_neg
      (x := ↑(2 : ℕ) * Real.pi / 16) 2 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(3 : ℕ) * Real.pi / 16) = cosine 3
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce
      (x := ↑(3 : ℕ) * Real.pi / 16) 0 (by push_cast; ring)]
  · change 1 * Real.cos (↑(9 : ℕ) * Real.pi / 16) = -cosine 7
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce_neg
      (x := ↑(7 : ℕ) * Real.pi / 16) 1 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(15 : ℕ) * Real.pi / 16) = -cosine 1
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce_neg
      (x := ↑(1 : ℕ) * Real.pi / 16) 1 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(21 : ℕ) * Real.pi / 16) = -cosine 5
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce
      (x := ↑(5 : ℕ) * Real.pi / 16) 1 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(27 : ℕ) * Real.pi / 16) = cosine 5
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce_neg
      (x := ↑(5 : ℕ) * Real.pi / 16) 2 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(33 : ℕ) * Real.pi / 16) = cosine 1
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce
      (x := ↑(1 : ℕ) * Real.pi / 16) 2 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(39 : ℕ) * Real.pi / 16) = cosine 7
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce
      (x := ↑(7 : ℕ) * Real.pi / 16) 2 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(45 : ℕ) * Real.pi / 16) = -cosine 3
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce_neg
      (x := ↑(3 : ℕ) * Real.pi / 16) 3 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(4 : ℕ) * Real.pi / 16) = cosine 4
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce
      (x := ↑(4 : ℕ) * Real.pi / 16) 0 (by push_cast; ring)]
  · change 1 * Real.cos (↑(12 : ℕ) * Real.pi / 16) = -cosine 4
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce_neg
      (x := ↑(4 : ℕ) * Real.pi / 16) 1 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(20 : ℕ) * Real.pi / 16) = -cosine 4
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce
      (x := ↑(4 : ℕ) * Real.pi / 16) 1 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(28 : ℕ) * Real.pi / 16) = cosine 4
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce_neg
      (x := ↑(4 : ℕ) * Real.pi / 16) 2 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(36 : ℕ) * Real.pi / 16) = cosine 4
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce
      (x := ↑(4 : ℕ) * Real.pi / 16) 2 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(44 : ℕ) * Real.pi / 16) = -cosine 4
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce_neg
      (x := ↑(4 : ℕ) * Real.pi / 16) 3 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(52 : ℕ) * Real.pi / 16) = -cosine 4
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce
      (x := ↑(4 : ℕ) * Real.pi / 16) 3 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(60 : ℕ) * Real.pi / 16) = cosine 4
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce_neg
      (x := ↑(4 : ℕ) * Real.pi / 16) 4 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(5 : ℕ) * Real.pi / 16) = cosine 5
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce
      (x := ↑(5 : ℕ) * Real.pi / 16) 0 (by push_cast; ring)]
  · change 1 * Real.cos (↑(15 : ℕ) * Real.pi / 16) = -cosine 1
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce_neg
      (x := ↑(1 : ℕ) * Real.pi / 16) 1 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(25 : ℕ) * Real.pi / 16) = cosine 7
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce_neg
      (x := ↑(7 : ℕ) * Real.pi / 16) 2 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(35 : ℕ) * Real.pi / 16) = cosine 3
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce
      (x := ↑(3 : ℕ) * Real.pi / 16) 2 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(45 : ℕ) * Real.pi / 16) = -cosine 3
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce_neg
      (x := ↑(3 : ℕ) * Real.pi / 16) 3 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(55 : ℕ) * Real.pi / 16) = -cosine 7
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce
      (x := ↑(7 : ℕ) * Real.pi / 16) 3 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(65 : ℕ) * Real.pi / 16) = cosine 1
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce
      (x := ↑(1 : ℕ) * Real.pi / 16) 4 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(75 : ℕ) * Real.pi / 16) = -cosine 5
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce_neg
      (x := ↑(5 : ℕ) * Real.pi / 16) 5 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(6 : ℕ) * Real.pi / 16) = cosine 6
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce
      (x := ↑(6 : ℕ) * Real.pi / 16) 0 (by push_cast; ring)]
  · change 1 * Real.cos (↑(18 : ℕ) * Real.pi / 16) = -cosine 2
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce
      (x := ↑(2 : ℕ) * Real.pi / 16) 1 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(30 : ℕ) * Real.pi / 16) = cosine 2
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce_neg
      (x := ↑(2 : ℕ) * Real.pi / 16) 2 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(42 : ℕ) * Real.pi / 16) = -cosine 6
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce_neg
      (x := ↑(6 : ℕ) * Real.pi / 16) 3 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(54 : ℕ) * Real.pi / 16) = -cosine 6
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce
      (x := ↑(6 : ℕ) * Real.pi / 16) 3 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(66 : ℕ) * Real.pi / 16) = cosine 2
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce
      (x := ↑(2 : ℕ) * Real.pi / 16) 4 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(78 : ℕ) * Real.pi / 16) = -cosine 2
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce_neg
      (x := ↑(2 : ℕ) * Real.pi / 16) 5 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(90 : ℕ) * Real.pi / 16) = cosine 6
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce_neg
      (x := ↑(6 : ℕ) * Real.pi / 16) 6 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(7 : ℕ) * Real.pi / 16) = cosine 7
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce
      (x := ↑(7 : ℕ) * Real.pi / 16) 0 (by push_cast; ring)]
  · change 1 * Real.cos (↑(21 : ℕ) * Real.pi / 16) = -cosine 5
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce
      (x := ↑(5 : ℕ) * Real.pi / 16) 1 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(35 : ℕ) * Real.pi / 16) = cosine 3
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce
      (x := ↑(3 : ℕ) * Real.pi / 16) 2 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(49 : ℕ) * Real.pi / 16) = -cosine 1
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce
      (x := ↑(1 : ℕ) * Real.pi / 16) 3 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(63 : ℕ) * Real.pi / 16) = cosine 1
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce_neg
      (x := ↑(1 : ℕ) * Real.pi / 16) 4 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(77 : ℕ) * Real.pi / 16) = -cosine 3
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce_neg
      (x := ↑(3 : ℕ) * Real.pi / 16) 5 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(91 : ℕ) * Real.pi / 16) = cosine 5
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce_neg
      (x := ↑(5 : ℕ) * Real.pi / 16) 6 (by push_cast; ring)]
    norm_num
  · change 1 * Real.cos (↑(105 : ℕ) * Real.pi / 16) = -cosine 7
    rw [one_mul, cosine, Circuits.Algebraic.cos_reduce_neg
      (x := ↑(7 : ℕ) * Real.pi / 16) 7 (by push_cast; ring)]
    norm_num

private theorem scaledProduct_eq (i j : ℕ) (a : ℝ) :
    scaledProduct i j a = cosine i * cosine j / 4 * a := by
  unfold scaledProduct
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := h
    rw [← zeroScale, one_div]
    linear_combination (-a / 8) * Circuits.Algebraic.inv_sqrt_two_relation
  · rcases le_total i j with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, mul_comm (cosine j)]

private theorem signedProduct_eq (p q : Bool × ℕ) (a : ℝ) :
    signedProduct p q a = amplitude p * amplitude q / 4 * a := by
  obtain ⟨s, i⟩ := p
  obtain ⟨t, j⟩ := q
  cases s <;> cases t <;> simp [signedProduct, scaledProduct_eq, amplitude]
  all_goals ring
/-- Every row is the dot product with the two normalized cosine factors. -/
theorem correct (a : Fin 64 → ℝ) (k : Fin 64) :
    program a k = jpegForwardDiscreteCosineTransform a k := by
  simp only [program, jpegForwardDiscreteCosineTransform, Matrix.mulVecLin_apply,
    Matrix.mulVec, dotProduct, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [signedProduct_eq, ← jpegFactor, ← jpegFactor]
  ring

end Circuits.C012650
