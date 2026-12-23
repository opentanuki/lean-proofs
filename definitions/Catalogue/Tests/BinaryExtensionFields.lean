import Catalogue.BinaryExtensionFields

/-! Checks of the binary field definitions against the records O000378, M001361, M001362,
M001363, M001364, and M001365, for `g := y^5 + y^2 + 1`, the field with `32` elements. The values
were computed outside Lean from the records' formulas: products reduced modulo `g`, the trace
`a + a^2 + a^4 + a^8 + a^16`, the inverse `a^30`, and the carry-less product
`z_k = ∑ i + j = k, u_i v_j` of two words of `16` bits. Products are checked by computing with the
bits of natural numbers (`bitsEval_mulModBits`), where the natural number `M` stands for
`∑ M_i y^i`. -/

namespace Catalogue.Tests.BinaryExtensionFields

open Catalogue OpenTanuki MvPolynomial Module

/-- The trinomial `g := y^5 + y^2 + 1`. -/
noncomputable abbrev g : Polynomial (ZMod 2) := Polynomial.X ^ 5 + Polynomial.X ^ 2 + 1

theorem hdeg : g.degree ≤ 5 := by
  unfold g
  compute_degree!

theorem hcoeff : g.coeff 5 = 1 := by
  simp [g, Polynomial.coeff_X_pow, Polynomial.coeff_one]

noncomputable abbrev b : Basis (Fin 5) (ZMod 2) (BinaryExtensionFields g) :=
  BinaryExtensionFields.basis 5 g hdeg hcoeff

/-- The class `y` of the variable. -/
noncomputable abbrev y : BinaryExtensionFields g := AdjoinRoot.root g

theorem two_eq_zero : (2 : BinaryExtensionFields g) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 2) (BinaryExtensionFields g)) 2,
    show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero]

theorem y_rel : y ^ 5 = y ^ 2 + 1 := by
  have h := AdjoinRoot.eval₂_root g
  simp only [g, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_one] at h
  linear_combination h - (y ^ 2 + 1) * two_eq_zero

theorem basis_apply (i : Fin 5) : b i = y ^ (i : ℕ) :=
  monicQuotientBasis_apply _ _ _ _ i

theorem bits_mask : bitsEval y 0b100101 = 0 := by
  rw [bitsEval_eq_sum y 6 _ (by norm_num)]
  simp (config := { decide := true }) [Finset.sum_range_succ]
  linear_combination y_rel + (y ^ 2 + 1) * two_eq_zero

/-- The element with bits `M`. -/
noncomputable def el (M : ℕ) : BinaryExtensionFields g := bitsEval y M

theorem el_eq (M : ℕ) (hM : M < 32) :
    el M = b.equivFun.symm fun i => if M.testBit i then 1 else 0 :=
  bitsEval_eq_equivFun_symm b y basis_apply M hM

theorem repr_el (M : ℕ) (hM : M < 32) (i : Fin 5) :
    b.repr (el M) i = if M.testBit i then 1 else 0 := by
  rw [el_eq M hM, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

theorem el_mul (a c : ℕ) (ha : a < 32) : el a * el c = el (mulModBits 5 0b100101 5 a c) := by
  rw [el, el, el, bitsEval_mulModBits y two_eq_zero _ _ bits_mask,
    Nat.mod_eq_of_lt (by norm_num; omega)]

theorem el_pow2 (k : ℕ) : el (2 ^ k) = y ^ k := by
  induction k with
  | zero => exact bitsEval_one y
  | succ k ih => rw [el, pow_succ', bitsEval_two_mul, ← el, ih, pow_succ']

/-! Products of basis elements: `y^4 y = y^2 + 1` and `y^4 y^4 = y^3 + y^2 + 1`. -/

example : b 4 * b 1 = b 2 + b 0 := by
  simp only [basis_apply]
  rw [← pow_add]
  exact y_rel.trans (by simp)

example : b 4 * b 4 = b 3 + b 2 + b 0 := by
  simp only [basis_apply]
  rw [← pow_add, show ((4 : Fin 5) : ℕ) = 4 from rfl, show ((3 : Fin 5) : ℕ) = 3 from rfl,
    show ((2 : Fin 5) : ℕ) = 2 from rfl, show ((0 : Fin 5) : ℕ) = 0 from rfl]
  linear_combination (y ^ 3 + 1) * y_rel

/-! Multiplication: `{10011} · {01011} = {11100}`. -/

example : binaryFieldMultiplication g (el 0b10011) (el 0b01011) = el 0b11100 := by
  rw [binaryFieldMultiplication, LinearMap.mul_apply', el_mul _ _ (by norm_num)]
  exact congrArg el (by decide +kernel)

/-! Squaring: the square of `{10011}` is `{01000}`. -/

example : (fun k => eval (fun i : Fin 5 => if Nat.testBit 0b10011 i then 1 else 0)
      (binaryFieldSquaring 5 g hdeg hcoeff k)) =
    fun k : Fin 5 => (if Nat.testBit 0b01000 k then 1 else 0 : ZMod 2) := by
  funext k
  have e := eval_diagonalPolynomial b b (LinearMap.mul (ZMod 2) (BinaryExtensionFields g))
    (el 0b10011) k
  have hr : (b.repr (el 0b10011) : Fin 5 → ZMod 2) =
      fun i : Fin 5 => if Nat.testBit 0b10011 i then 1 else 0 :=
    funext (repr_el _ (by norm_num))
  rw [hr, LinearMap.mul_apply', el_mul _ _ (by norm_num),
    show mulModBits 5 0b100101 5 0b10011 0b10011 = 0b01000 by decide +kernel,
    repr_el _ (by norm_num)] at e
  exact e

/-! The trace of `a := {10011}`: `tr(M_a) = 1`, and `a + a^2 + a^4 + a^8 + a^16 = 1`. -/

example : binaryFieldTrace 5 g hdeg hcoeff (el 0b10011) 0 = 1 := by
  rw [binaryFieldTrace, traceForm_apply, Fin.sum_univ_five]
  have hb : ∀ i : Fin 5, b i = el (2 ^ (i : ℕ)) := fun i => by rw [el_pow2, basis_apply]
  simp only [hb, el_mul _ _ (by norm_num : 0b10011 < 32)]
  rw [repr_el _ (by decide +kernel), repr_el _ (by decide +kernel), repr_el _ (by decide +kernel),
    repr_el _ (by decide +kernel), repr_el _ (by decide +kernel)]
  decide +kernel

/-- The traces of `y^3 = {01000}` and `y = {00010}` are `1` and `0`, which the map `a ↦ a_0` does
not give for `y^3`. -/
example : binaryFieldTrace 5 g hdeg hcoeff (el 0b01000) 0 = 1 ∧
    binaryFieldTrace 5 g hdeg hcoeff (el 0b00010) 0 = 0 := by
  have hb : ∀ i : Fin 5, b i = el (2 ^ (i : ℕ)) := fun i => by rw [el_pow2, basis_apply]
  constructor <;>
  · rw [binaryFieldTrace, traceForm_apply, Fin.sum_univ_five]
    simp only [hb, el_mul _ _ (by norm_num : 0b01000 < 32), el_mul _ _ (by norm_num : 0b00010 < 32)]
    rw [repr_el _ (by decide +kernel), repr_el _ (by decide +kernel), repr_el _ (by decide +kernel),
      repr_el _ (by decide +kernel), repr_el _ (by decide +kernel)]
    decide +kernel

example : el 0b10011 + el 0b10011 ^ 2 + el 0b10011 ^ 4 + el 0b10011 ^ 8 + el 0b10011 ^ 16 =
    1 := by
  have h2 : el 0b10011 ^ 2 = el 0b01000 := by
    rw [pow_two, el_mul _ _ (by norm_num)]
    exact congrArg el (by decide +kernel)
  have h4 : el 0b10011 ^ 4 = el 0b01010 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, h2, pow_two, el_mul _ _ (by norm_num)]
    exact congrArg el (by decide +kernel)
  have h8 : el 0b10011 ^ 8 = el 0b01110 := by
    rw [show 8 = 4 * 2 from rfl, pow_mul, h4, pow_two, el_mul _ _ (by norm_num)]
    exact congrArg el (by decide +kernel)
  have h16 : el 0b10011 ^ 16 = el 0b11110 := by
    rw [show 16 = 8 * 2 from rfl, pow_mul, h8, pow_two, el_mul _ _ (by norm_num)]
    exact congrArg el (by decide +kernel)
  rw [h2, h4, h8, h16, el, el, el, el, el, ← bitsEval_xor y two_eq_zero,
    ← bitsEval_xor y two_eq_zero, ← bitsEval_xor y two_eq_zero, ← bitsEval_xor y two_eq_zero,
    ← bitsEval_one y]
  exact congrArg (bitsEval y) (by decide +kernel)

/-! The inverse of `a := {10011}` is `a^30 = {11101}`. -/

example :
    let P := mulMatrixPolynomial b
    let N := P.adjugate.mulVec fun o => C (b.repr 1 o)
    (∀ k, binaryFieldInverse 5 g hdeg hcoeff k =
        algebraMap _ (StraightLine.Division.RatFun 5 (ZMod 2)) (N k) / algebraMap _ _ P.det) ∧
      aeval (fun i : Fin 5 => if Nat.testBit 0b10011 i then (1 : ZMod 2) else 0) P.det ≠ 0 ∧
      ∀ k, aeval (fun i : Fin 5 => if Nat.testBit 0b10011 i then (1 : ZMod 2) else 0) (N k) =
        aeval (fun i : Fin 5 => if Nat.testBit 0b10011 i then (1 : ZMod 2) else 0) P.det *
          (if Nat.testBit 0b11101 k then 1 else 0) := by
  have hinv : el 0b10011 * el 0b11101 = 1 := by
    rw [el_mul _ _ (by norm_num), el, ← bitsEval_one y]
    exact congrArg (bitsEval y) (by decide +kernel)
  have h := inverseRational_spec b _ _ hinv (by rw [mul_comm]; exact hinv)
  have hr : ∀ M (hM : M < 32), (b.repr (el M) : Fin 5 → ZMod 2) =
      fun i : Fin 5 => if M.testBit i then 1 else 0 := fun M hM => funext (repr_el M hM)
  rw [hr _ (by norm_num), hr _ (by norm_num)] at h
  exact h

/-- The inverse is a formal inverse: the generic element times the element with the coordinates
`binaryFieldInverse` has the coordinates of `1`, as rational functions. -/
example : coordMul b (StraightLine.Division.RatFun 5 (ZMod 2)) (StraightLine.Division.vars 5 _)
    (binaryFieldInverse 5 g hdeg hcoeff) = coordOne b _ :=
  coordMul_vars_inverseRational b

/-! Carry-less multiplication of the words `b5a3` and `7c19` of `16` bits is `37f3468b`. -/

example : carryLessMultiplication 16 (fun i => if Nat.testBit 0xb5a3 i then 1 else 0)
    (fun i => if Nat.testBit 0x7c19 i then 1 else 0) =
      fun k : Fin (16 + 16 - 1) => (if Nat.testBit 0x37f3468b k then 1 else 0 : ZMod 2) := by
  rw [carryLessMultiplication, tensorBilin_apply]
  decide +kernel

end Catalogue.Tests.BinaryExtensionFields
