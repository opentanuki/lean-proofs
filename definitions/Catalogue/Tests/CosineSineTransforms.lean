import Catalogue.Maps.DiscreteCosineTransformI
import Catalogue.Maps.DiscreteCosineTransformII
import Catalogue.Maps.DiscreteCosineTransformIII
import Catalogue.Maps.DiscreteCosineTransformIV
import Catalogue.Maps.DiscreteSineTransformI
import Catalogue.Maps.DiscreteSineTransformII
import Catalogue.Maps.DiscreteSineTransformIII
import Catalogue.Maps.DiscreteSineTransformIV
import Mathlib.Tactic.IntervalCases

/-! Checks of the definitions of M001263 to M001270 against the records: the full matrices of the
discrete cosine and sine transforms at sizes where every entry is a known value of the cosine or
the sine, computed outside Lean from the records' formulas, namely the type-I cosine transform of
length 4, the types II and III of length 3, the type-I sine transform of length 3, and the
types IV of length 2, whose entries involve `cos(π/8) = √(2 + √2)/2` and
`sin(π/8) = √(2 - √2)/2`. The entry in row `k` and column `j` is the coordinate `k` of the image
of the `j`-th standard basis vector. -/

namespace Catalogue.Tests.CosineSineTransforms

open Catalogue Real

/-! ### Values of the cosine and sine at multiples of `π/6`, `π/4`, and `π/8` -/

/-- `cos(mπ/6)` for `m = 0, …, 11`. -/
noncomputable def cos6 : ℕ → ℝ
  | 0 => 1 | 1 => √3 / 2 | 2 => 1 / 2 | 3 => 0 | 4 => -(1 / 2) | 5 => -(√3 / 2) | 6 => -1
  | 7 => -(√3 / 2) | 8 => -(1 / 2) | 9 => 0 | 10 => 1 / 2 | _ => √3 / 2

/-- `sin(mπ/6)` for `m = 0, …, 11`. -/
noncomputable def sin6 : ℕ → ℝ
  | 0 => 0 | 1 => 1 / 2 | 2 => √3 / 2 | 3 => 1 | 4 => √3 / 2 | 5 => 1 / 2 | 6 => 0
  | 7 => -(1 / 2) | 8 => -(√3 / 2) | 9 => -1 | 10 => -(√3 / 2) | _ => -(1 / 2)

/-- `sin(mπ/4)` for `m = 0, …, 7`. -/
noncomputable def sin4 : ℕ → ℝ
  | 0 => 0 | 1 => √2 / 2 | 2 => 1 | 3 => √2 / 2 | 4 => 0 | 5 => -(√2 / 2) | 6 => -1
  | _ => -(√2 / 2)

/-- `m x` is `(m mod d) x` plus a multiple of `2π` when `d x = 2π`. -/
theorem reduce_mod (m d : ℕ) (x : ℝ) (hx : (d : ℝ) * x = 2 * π) :
    (m : ℝ) * x = ((m % d : ℕ) : ℝ) * x + ((m / d : ℕ) : ℝ) * (2 * π) := by
  have h : (m : ℝ) = ((m % d : ℕ) : ℝ) + d * ((m / d : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div m d).symm
  rw [h, ← hx]
  ring

/-- The cosine at multiples of `π/6`. -/
theorem cos_mul_pi_div_six (m : ℕ) : cos (m * (π / 6)) = cos6 (m % 12) := by
  rw [reduce_mod m 12 (π / 6) (by push_cast; ring), cos_add_nat_mul_two_pi]
  have h12 : m % 12 < 12 := Nat.mod_lt _ (by norm_num)
  interval_cases (m % 12)
  · simp [cos6]
  · rw [show ((1 : ℕ) : ℝ) * (π / 6) = π / 6 by push_cast; ring, cos_pi_div_six]; rfl
  · rw [show ((2 : ℕ) : ℝ) * (π / 6) = π / 3 by push_cast; ring, cos_pi_div_three]; rfl
  · rw [show ((3 : ℕ) : ℝ) * (π / 6) = π / 2 by push_cast; ring, cos_pi_div_two]; rfl
  · rw [show ((4 : ℕ) : ℝ) * (π / 6) = π - π / 3 by push_cast; ring, cos_pi_sub,
      cos_pi_div_three]; rfl
  · rw [show ((5 : ℕ) : ℝ) * (π / 6) = π - π / 6 by push_cast; ring, cos_pi_sub,
      cos_pi_div_six]; rfl
  · rw [show ((6 : ℕ) : ℝ) * (π / 6) = π by push_cast; ring, cos_pi]; rfl
  · rw [show ((7 : ℕ) : ℝ) * (π / 6) = π / 6 + π by push_cast; ring, cos_add_pi,
      cos_pi_div_six]; rfl
  · rw [show ((8 : ℕ) : ℝ) * (π / 6) = π / 3 + π by push_cast; ring, cos_add_pi,
      cos_pi_div_three]; rfl
  · rw [show ((9 : ℕ) : ℝ) * (π / 6) = π / 2 + π by push_cast; ring, cos_add_pi,
      cos_pi_div_two]; simp [cos6]
  · rw [show ((10 : ℕ) : ℝ) * (π / 6) = -(π / 3) + 2 * π by push_cast; ring, cos_add_two_pi,
      cos_neg, cos_pi_div_three]; rfl
  · rw [show ((11 : ℕ) : ℝ) * (π / 6) = -(π / 6) + 2 * π by push_cast; ring, cos_add_two_pi,
      cos_neg, cos_pi_div_six]; rfl

/-- The sine at multiples of `π/6`. -/
theorem sin_mul_pi_div_six (m : ℕ) : sin (m * (π / 6)) = sin6 (m % 12) := by
  rw [reduce_mod m 12 (π / 6) (by push_cast; ring), sin_add_nat_mul_two_pi]
  have h12 : m % 12 < 12 := Nat.mod_lt _ (by norm_num)
  interval_cases (m % 12)
  · simp [sin6]
  · rw [show ((1 : ℕ) : ℝ) * (π / 6) = π / 6 by push_cast; ring, sin_pi_div_six]; rfl
  · rw [show ((2 : ℕ) : ℝ) * (π / 6) = π / 3 by push_cast; ring, sin_pi_div_three]; rfl
  · rw [show ((3 : ℕ) : ℝ) * (π / 6) = π / 2 by push_cast; ring, sin_pi_div_two]; rfl
  · rw [show ((4 : ℕ) : ℝ) * (π / 6) = π - π / 3 by push_cast; ring, sin_pi_sub,
      sin_pi_div_three]; rfl
  · rw [show ((5 : ℕ) : ℝ) * (π / 6) = π - π / 6 by push_cast; ring, sin_pi_sub,
      sin_pi_div_six]; rfl
  · rw [show ((6 : ℕ) : ℝ) * (π / 6) = π by push_cast; ring, sin_pi]; rfl
  · rw [show ((7 : ℕ) : ℝ) * (π / 6) = π / 6 + π by push_cast; ring, sin_add_pi,
      sin_pi_div_six]; rfl
  · rw [show ((8 : ℕ) : ℝ) * (π / 6) = π / 3 + π by push_cast; ring, sin_add_pi,
      sin_pi_div_three]; rfl
  · rw [show ((9 : ℕ) : ℝ) * (π / 6) = π / 2 + π by push_cast; ring, sin_add_pi,
      sin_pi_div_two]; rfl
  · rw [show ((10 : ℕ) : ℝ) * (π / 6) = -(π / 3) + 2 * π by push_cast; ring, sin_add_two_pi,
      sin_neg, sin_pi_div_three]; rfl
  · rw [show ((11 : ℕ) : ℝ) * (π / 6) = -(π / 6) + 2 * π by push_cast; ring, sin_add_two_pi,
      sin_neg, sin_pi_div_six]; rfl

/-- The sine at multiples of `π/4`. -/
theorem sin_mul_pi_div_four (m : ℕ) : sin (m * (π / 4)) = sin4 (m % 8) := by
  rw [reduce_mod m 8 (π / 4) (by push_cast; ring), sin_add_nat_mul_two_pi]
  have h8 : m % 8 < 8 := Nat.mod_lt _ (by norm_num)
  interval_cases (m % 8)
  · simp [sin4]
  · rw [show ((1 : ℕ) : ℝ) * (π / 4) = π / 4 by push_cast; ring, sin_pi_div_four]; rfl
  · rw [show ((2 : ℕ) : ℝ) * (π / 4) = π / 2 by push_cast; ring, sin_pi_div_two]; rfl
  · rw [show ((3 : ℕ) : ℝ) * (π / 4) = π - π / 4 by push_cast; ring, sin_pi_sub,
      sin_pi_div_four]; rfl
  · rw [show ((4 : ℕ) : ℝ) * (π / 4) = π by push_cast; ring, sin_pi]; rfl
  · rw [show ((5 : ℕ) : ℝ) * (π / 4) = π / 4 + π by push_cast; ring, sin_add_pi,
      sin_pi_div_four]; rfl
  · rw [show ((6 : ℕ) : ℝ) * (π / 4) = π / 2 + π by push_cast; ring, sin_add_pi,
      sin_pi_div_two]; rfl
  · rw [show ((7 : ℕ) : ℝ) * (π / 4) = -(π / 4) + 2 * π by push_cast; ring, sin_add_two_pi,
      sin_neg, sin_pi_div_four]; rfl

/-- `cos(mπ/8)` for `m = 1, 3, 9`. -/
theorem cos_odd_pi_div_eight (m : ℕ) (hm : m = 1 ∨ m = 3 ∨ m = 9) :
    cos (m * (π / 8)) =
      if m = 1 then √(2 + √2) / 2 else if m = 3 then √(2 - √2) / 2 else -(√(2 + √2) / 2) := by
  rcases hm with rfl | rfl | rfl
  · rw [show ((1 : ℕ) : ℝ) * (π / 8) = π / 8 by push_cast; ring, cos_pi_div_eight]; rfl
  · rw [show ((3 : ℕ) : ℝ) * (π / 8) = π / 2 - π / 8 by push_cast; ring, cos_pi_div_two_sub,
      sin_pi_div_eight]; rfl
  · rw [show ((9 : ℕ) : ℝ) * (π / 8) = π / 8 + π by push_cast; ring, cos_add_pi,
      cos_pi_div_eight]; rfl

/-- `sin(mπ/8)` for `m = 1, 3, 9`. -/
theorem sin_odd_pi_div_eight (m : ℕ) (hm : m = 1 ∨ m = 3 ∨ m = 9) :
    sin (m * (π / 8)) =
      if m = 1 then √(2 - √2) / 2 else if m = 3 then √(2 + √2) / 2 else -(√(2 - √2) / 2) := by
  rcases hm with rfl | rfl | rfl
  · rw [show ((1 : ℕ) : ℝ) * (π / 8) = π / 8 by push_cast; ring, sin_pi_div_eight]; rfl
  · rw [show ((3 : ℕ) : ℝ) * (π / 8) = π / 2 - π / 8 by push_cast; ring, sin_pi_div_two_sub,
      cos_pi_div_eight]; rfl
  · rw [show ((9 : ℕ) : ℝ) * (π / 8) = π / 8 + π by push_cast; ring, sin_add_pi,
      sin_pi_div_eight]; rfl

/-- The image of a standard basis vector under a matrix is the column of the matrix. -/
theorem mulVecLin_single {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (j k : Fin n) :
    M.mulVecLin (Pi.single j 1) k = M k j := by
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply]

/-! ### Type I cosine transform of length 4 -/

/-- The column `j` of the type-I cosine transform: `1/2` for `j = 0`, `(-1)^k/2` for `j = n - 1`, and `cos(πjk/(n - 1))` otherwise. -/
theorem dct1_single (n : ℕ) (hn : 2 ≤ n) (j k : Fin n) :
    discreteCosineTransformI n hn (Pi.single j 1) k =
      if (j : ℕ) = 0 then 1 / 2 else if (j : ℕ) = n - 1 then (-1) ^ (k : ℕ) / 2
        else cos (π * j * k / (n - 1)) := by
  simp only [discreteCosineTransformI, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
  have h0 : (⟨0, by omega⟩ : Fin n) = j ↔ (j : ℕ) = 0 := by rw [Fin.ext_iff, eq_comm]
  have h1 : (⟨n - 1, by omega⟩ : Fin n) = j ↔ (j : ℕ) = n - 1 := by rw [Fin.ext_iff, eq_comm]
  simp only [h0, h1]
  have hj := j.isLt
  split_ifs <;> (try (exfalso; omega)) <;> ring

/-- The angles of the type-I cosine transform of length 4 are multiples of `π/6`. -/
theorem angle1 (j k : Fin 4) :
    π * ((j : ℕ) : ℝ) * ((k : ℕ) : ℝ) / (((4 : ℕ) : ℝ) - 1) = ((2 * j * k : ℕ) : ℝ) * (π / 6) := by
  push_cast
  ring

/-- The matrix of the type-I cosine transform of length 4. -/
example (j k : Fin 4) : discreteCosineTransformI 4 (by norm_num) (Pi.single j 1) k =
    !![1 / 2, 1, 1, 1 / 2; 1 / 2, 1 / 2, -(1 / 2), -(1 / 2); 1 / 2, -(1 / 2), -(1 / 2), 1 / 2;
      1 / 2, -1, 1, -(1 / 2)] k j := by
  rw [dct1_single, angle1, cos_mul_pi_div_six]
  fin_cases j <;> fin_cases k <;> norm_num [cos6]

/-! ### Types II and III of length 3 -/

/-- The angles of the type-II cosine transform of length 3 are multiples of `π/6`. -/
theorem angle2 (j k : Fin 3) :
    π / ((3 : ℕ) : ℝ) * (((j : ℕ) : ℝ) + 1 / 2) * ((k : ℕ) : ℝ) =
      (((2 * j + 1) * k : ℕ) : ℝ) * (π / 6) := by
  push_cast
  ring

/-- The matrix of the type-II cosine transform of length 3. -/
example (j k : Fin 3) : discreteCosineTransformII 3 (Pi.single j 1) k =
    !![1, 1, 1; √3 / 2, 0, -(√3 / 2); 1 / 2, -1, 1 / 2] k j := by
  rw [discreteCosineTransformII, mulVecLin_single, Matrix.of_apply, angle2, cos_mul_pi_div_six]
  fin_cases j <;> fin_cases k <;> norm_num [cos6]

/-- The angles of the type-III cosine transform of length 3 are multiples of `π/6`. -/
theorem angle3 (j k : Fin 3) :
    π / ((3 : ℕ) : ℝ) * ((j : ℕ) : ℝ) * (((k : ℕ) : ℝ) + 1 / 2) =
      ((j * (2 * k + 1) : ℕ) : ℝ) * (π / 6) := by
  push_cast
  ring

/-- The matrix of the type-III cosine transform of length 3. -/
example (j k : Fin 3) : discreteCosineTransformIII 3 (Pi.single j 1) k =
    !![1 / 2, √3 / 2, 1 / 2; 1 / 2, 0, -1; 1 / 2, -(√3 / 2), 1 / 2] k j := by
  rw [discreteCosineTransformIII, mulVecLin_single, Matrix.of_apply, angle3, cos_mul_pi_div_six]
  fin_cases j <;> fin_cases k <;> norm_num [cos6]

/-- The matrix of the type-II sine transform of length 3. -/
example (j k : Fin 3) : discreteSineTransformII 3 (Pi.single j 1) k =
    !![1 / 2, 1, 1 / 2; √3 / 2, 0, -(√3 / 2); 1, -1, 1] k j := by
  rw [discreteSineTransformII, mulVecLin_single, Matrix.of_apply,
    show π / ((3 : ℕ) : ℝ) * (((j : ℕ) : ℝ) + 1 / 2) * (((k : ℕ) : ℝ) + 1) =
      (((2 * j + 1) * (k + 1) : ℕ) : ℝ) * (π / 6) by push_cast; ring, sin_mul_pi_div_six]
  fin_cases j <;> fin_cases k <;> norm_num [sin6]

/-- The matrix of the type-III sine transform of length 3. -/
example (j k : Fin 3) : discreteSineTransformIII 3 (Pi.single j 1) k =
    !![1 / 2, √3 / 2, 1 / 2; 1, 0, -(1 / 2); 1 / 2, -(√3 / 2), 1 / 2] k j := by
  rw [discreteSineTransformIII, mulVecLin_single, Matrix.of_apply,
    show π / ((3 : ℕ) : ℝ) * (((j : ℕ) : ℝ) + 1) * (((k : ℕ) : ℝ) + 1 / 2) =
      (((j + 1) * (2 * k + 1) : ℕ) : ℝ) * (π / 6) by push_cast; ring, sin_mul_pi_div_six]
  fin_cases j <;> fin_cases k <;> norm_num [sin6]

/-! ### Type I sine transform of length 3 -/

/-- The matrix of the type-I sine transform of length 3. -/
example (j k : Fin 3) : discreteSineTransformI 3 (Pi.single j 1) k =
    !![√2 / 2, 1, √2 / 2; 1, 0, -1; √2 / 2, -1, √2 / 2] k j := by
  rw [discreteSineTransformI, mulVecLin_single, Matrix.of_apply,
    show π * (((j : ℕ) : ℝ) + 1) * (((k : ℕ) : ℝ) + 1) / (((3 : ℕ) : ℝ) + 1) =
      (((j + 1) * (k + 1) : ℕ) : ℝ) * (π / 4) by push_cast; ring, sin_mul_pi_div_four]
  fin_cases j <;> fin_cases k <;> norm_num [sin4]

/-! ### Types IV of length 2 -/

/-- The products `(2j + 1)(2k + 1)` for `j, k < 2` are `1`, `3`, or `9`. -/
theorem odd_eight : ∀ j k : Fin 2,
    (2 * (j : ℕ) + 1) * (2 * k + 1) = 1 ∨ (2 * (j : ℕ) + 1) * (2 * k + 1) = 3 ∨
      (2 * (j : ℕ) + 1) * (2 * k + 1) = 9 := by
  decide

/-- The angles of the transforms of type IV of length 2 are odd multiples of `π/8`. -/
theorem angle4 (j k : Fin 2) :
    π / ((2 : ℕ) : ℝ) * (((j : ℕ) : ℝ) + 1 / 2) * (((k : ℕ) : ℝ) + 1 / 2) =
      (((2 * j + 1) * (2 * k + 1) : ℕ) : ℝ) * (π / 8) := by
  push_cast
  ring

/-- The matrix of the type-IV cosine transform of length 2. -/
example (j k : Fin 2) : discreteCosineTransformIV 2 (Pi.single j 1) k =
    !![√(2 + √2) / 2, √(2 - √2) / 2; √(2 - √2) / 2, -(√(2 + √2) / 2)] k j := by
  rw [discreteCosineTransformIV, mulVecLin_single, Matrix.of_apply, angle4,
    cos_odd_pi_div_eight _ (odd_eight j k)]
  fin_cases j <;> fin_cases k <;> norm_num

/-- The matrix of the type-IV sine transform of length 2. -/
example (j k : Fin 2) : discreteSineTransformIV 2 (Pi.single j 1) k =
    !![√(2 - √2) / 2, √(2 + √2) / 2; √(2 + √2) / 2, -(√(2 - √2) / 2)] k j := by
  rw [discreteSineTransformIV, mulVecLin_single, Matrix.of_apply, angle4,
    sin_odd_pi_div_eight _ (odd_eight j k)]
  fin_cases j <;> fin_cases k <;> norm_num

end Catalogue.Tests.CosineSineTransforms
