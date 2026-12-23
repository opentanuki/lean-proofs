import Catalogue.AesField

/-! Checks of the AES field definitions against the records O000375, M001350, M001351, M001352,
M001353, and M001354: the multiplication table of the object's page, the product
`{57} · {83} = {c1}` stated in the record, and the test vectors of FIPS 197 for the S-box,
`S({00}) = {63}` and `S({53}) = {ed}`, with the inverse S-box undoing them, and the value `{ca}` of
the rational inverse at `{53}`, the inverse pair of FIPS 197. Each identity between
polynomials in the generator `y` is checked over the integers as a combination of
`y^8 - y^4 - y^3 - y - 1` and `2`, with coefficients computed outside Lean. -/

namespace Catalogue.Tests.AesField

open Catalogue OpenTanuki MvPolynomial Module

/-- The generator `y` of the AES field. -/
noncomputable abbrev y : AesField := AdjoinRoot.root _

theorem two_eq_zero : (2 : AesField) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 2) AesField) 2, show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl,
    map_zero]

theorem y_pow_eight : y ^ 8 = y ^ 4 + y ^ 3 + y + 1 := by
  have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 8 + Polynomial.X ^ 4 + Polynomial.X ^ 3 +
    Polynomial.X + 1 : Polynomial (ZMod 2))
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_one] at h
  linear_combination h - (y ^ 4 + y ^ 3 + y + 1) * two_eq_zero

theorem basis_apply (i : Fin 8) : AesField.basis i = y ^ (i : ℕ) :=
  monicQuotientBasis_apply _ _ _ _ i

theorem ofByte_eq (b : ℕ) :
    AesField.ofByte b = ∑ i : Fin 8, if b.testBit i then y ^ (i : ℕ) else 0 := by
  simp [AesField.ofByte, Basis.equivFun_symm_apply, basis_apply, ite_smul]

theorem repr_ofByte (b : ℕ) (i : Fin 8) :
    AesField.basis.repr (AesField.ofByte b) i = if b.testBit i then 1 else 0 := by
  rw [AesField.ofByte, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

theorem ofByte_zero : AesField.ofByte 0 = 0 := by
  simp [ofByte_eq]

theorem pow_254 (z : AesField) :
    z ^ 254 = z ^ 2 * (z ^ 2) ^ 2 * ((z ^ 2) ^ 2) ^ 2 * (((z ^ 2) ^ 2) ^ 2) ^ 2 *
      ((((z ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 * (((((z ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 *
      ((((((z ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 := by
  ring

/-! The products `y^i y^j` for `i ≤ j`, against the multiplication table of the page. -/

example : AesField.basis 0 * AesField.basis 0 = AesField.basis 0 := by
  simp only [basis_apply, ← pow_add]
  rfl

example : AesField.basis 0 * AesField.basis 1 = AesField.basis 1 := by
  simp only [basis_apply, ← pow_add]
  rfl

example : AesField.basis 0 * AesField.basis 2 = AesField.basis 2 := by
  simp only [basis_apply, ← pow_add]
  rfl

example : AesField.basis 0 * AesField.basis 3 = AesField.basis 3 := by
  simp only [basis_apply, ← pow_add]
  rfl

example : AesField.basis 0 * AesField.basis 4 = AesField.basis 4 := by
  simp only [basis_apply, ← pow_add]
  rfl

example : AesField.basis 0 * AesField.basis 5 = AesField.basis 5 := by
  simp only [basis_apply, ← pow_add]
  rfl

example : AesField.basis 0 * AesField.basis 6 = AesField.basis 6 := by
  simp only [basis_apply, ← pow_add]
  rfl

example : AesField.basis 0 * AesField.basis 7 = AesField.basis 7 := by
  simp only [basis_apply, ← pow_add]
  rfl

example : AesField.basis 1 * AesField.basis 1 = AesField.basis 2 := by
  simp only [basis_apply, ← pow_add]
  rfl

example : AesField.basis 1 * AesField.basis 2 = AesField.basis 3 := by
  simp only [basis_apply, ← pow_add]
  rfl

example : AesField.basis 1 * AesField.basis 3 = AesField.basis 4 := by
  simp only [basis_apply, ← pow_add]
  rfl

example : AesField.basis 1 * AesField.basis 4 = AesField.basis 5 := by
  simp only [basis_apply, ← pow_add]
  rfl

example : AesField.basis 1 * AesField.basis 5 = AesField.basis 6 := by
  simp only [basis_apply, ← pow_add]
  rfl

example : AesField.basis 1 * AesField.basis 6 = AesField.basis 7 := by
  simp only [basis_apply, ← pow_add]
  rfl

example : AesField.basis 1 * AesField.basis 7 = AesField.basis 4 + AesField.basis 3 + AesField.basis 1 + AesField.basis 0 := by
  simp only [basis_apply]
  norm_num
  linear_combination (1) * y_pow_eight + (0) * two_eq_zero

example : AesField.basis 2 * AesField.basis 2 = AesField.basis 4 := by
  simp only [basis_apply, ← pow_add]
  rfl

example : AesField.basis 2 * AesField.basis 3 = AesField.basis 5 := by
  simp only [basis_apply, ← pow_add]
  rfl

example : AesField.basis 2 * AesField.basis 4 = AesField.basis 6 := by
  simp only [basis_apply, ← pow_add]
  rfl

example : AesField.basis 2 * AesField.basis 5 = AesField.basis 7 := by
  simp only [basis_apply, ← pow_add]
  rfl

example : AesField.basis 2 * AesField.basis 6 = AesField.basis 4 + AesField.basis 3 + AesField.basis 1 + AesField.basis 0 := by
  simp only [basis_apply]
  norm_num
  linear_combination (1) * y_pow_eight + (0) * two_eq_zero

example : AesField.basis 2 * AesField.basis 7 = AesField.basis 5 + AesField.basis 4 + AesField.basis 2 + AesField.basis 1 := by
  simp only [basis_apply]
  norm_num
  linear_combination (y) * y_pow_eight + (0) * two_eq_zero

example : AesField.basis 3 * AesField.basis 3 = AesField.basis 6 := by
  simp only [basis_apply, ← pow_add]
  rfl

example : AesField.basis 3 * AesField.basis 4 = AesField.basis 7 := by
  simp only [basis_apply, ← pow_add]
  rfl

example : AesField.basis 3 * AesField.basis 5 = AesField.basis 4 + AesField.basis 3 + AesField.basis 1 + AesField.basis 0 := by
  simp only [basis_apply]
  norm_num
  linear_combination (1) * y_pow_eight + (0) * two_eq_zero

example : AesField.basis 3 * AesField.basis 6 = AesField.basis 5 + AesField.basis 4 + AesField.basis 2 + AesField.basis 1 := by
  simp only [basis_apply]
  norm_num
  linear_combination (y) * y_pow_eight + (0) * two_eq_zero

example : AesField.basis 3 * AesField.basis 7 = AesField.basis 6 + AesField.basis 5 + AesField.basis 3 + AesField.basis 2 := by
  simp only [basis_apply]
  norm_num
  linear_combination (y ^ 2) * y_pow_eight + (0) * two_eq_zero

example : AesField.basis 4 * AesField.basis 4 = AesField.basis 4 + AesField.basis 3 + AesField.basis 1 + AesField.basis 0 := by
  simp only [basis_apply]
  norm_num
  linear_combination (1) * y_pow_eight + (0) * two_eq_zero

example : AesField.basis 4 * AesField.basis 5 = AesField.basis 5 + AesField.basis 4 + AesField.basis 2 + AesField.basis 1 := by
  simp only [basis_apply]
  norm_num
  linear_combination (y) * y_pow_eight + (0) * two_eq_zero

example : AesField.basis 4 * AesField.basis 6 = AesField.basis 6 + AesField.basis 5 + AesField.basis 3 + AesField.basis 2 := by
  simp only [basis_apply]
  norm_num
  linear_combination (y ^ 2) * y_pow_eight + (0) * two_eq_zero

example : AesField.basis 4 * AesField.basis 7 = AesField.basis 7 + AesField.basis 6 + AesField.basis 4 + AesField.basis 3 := by
  simp only [basis_apply]
  norm_num
  linear_combination (y ^ 3) * y_pow_eight + (0) * two_eq_zero

example : AesField.basis 5 * AesField.basis 5 = AesField.basis 6 + AesField.basis 5 + AesField.basis 3 + AesField.basis 2 := by
  simp only [basis_apply]
  norm_num
  linear_combination (y ^ 2) * y_pow_eight + (0) * two_eq_zero

example : AesField.basis 5 * AesField.basis 6 = AesField.basis 7 + AesField.basis 6 + AesField.basis 4 + AesField.basis 3 := by
  simp only [basis_apply]
  norm_num
  linear_combination (y ^ 3) * y_pow_eight + (0) * two_eq_zero

example : AesField.basis 5 * AesField.basis 7 = AesField.basis 7 + AesField.basis 5 + AesField.basis 3 + AesField.basis 1 + AesField.basis 0 := by
  simp only [basis_apply]
  norm_num
  linear_combination (1 + y ^ 4) * y_pow_eight + (y ^ 4) * two_eq_zero

example : AesField.basis 6 * AesField.basis 6 = AesField.basis 7 + AesField.basis 5 + AesField.basis 3 + AesField.basis 1 + AesField.basis 0 := by
  simp only [basis_apply]
  norm_num
  linear_combination (1 + y ^ 4) * y_pow_eight + (y ^ 4) * two_eq_zero

example : AesField.basis 6 * AesField.basis 7 = AesField.basis 6 + AesField.basis 3 + AesField.basis 2 + AesField.basis 0 := by
  simp only [basis_apply]
  norm_num
  linear_combination (1 + y + y ^ 5) * y_pow_eight + (y + y ^ 4 + y ^ 5) * two_eq_zero

example : AesField.basis 7 * AesField.basis 7 = AesField.basis 7 + AesField.basis 4 + AesField.basis 3 + AesField.basis 1 := by
  simp only [basis_apply]
  norm_num
  linear_combination (y + y ^ 2 + y ^ 6) * y_pow_eight + (y ^ 2 + y ^ 5 + y ^ 6) * two_eq_zero

/-! Bytes as polynomials in `y`. -/

theorem ofByte_53 : AesField.ofByte 0x53 = 1 + y + y ^ 4 + y ^ 6 := by
  rw [ofByte_eq]
  simp (config := { decide := true }) [Fin.sum_univ_eight]

theorem ofByte_57 : AesField.ofByte 0x57 = 1 + y + y ^ 2 + y ^ 4 + y ^ 6 := by
  rw [ofByte_eq]
  simp (config := { decide := true }) [Fin.sum_univ_eight]

theorem ofByte_83 : AesField.ofByte 0x83 = 1 + y + y ^ 7 := by
  rw [ofByte_eq]
  simp (config := { decide := true }) [Fin.sum_univ_eight]

theorem ofByte_C1 : AesField.ofByte 0xC1 = 1 + y ^ 6 + y ^ 7 := by
  rw [ofByte_eq]
  simp (config := { decide := true }) [Fin.sum_univ_eight]

theorem ofByte_CA : AesField.ofByte 0xCA = y + y ^ 3 + y ^ 6 + y ^ 7 := by
  rw [ofByte_eq]
  simp (config := { decide := true }) [Fin.sum_univ_eight]

theorem ofByte_ED : AesField.ofByte 0xED = 1 + y ^ 2 + y ^ 3 + y ^ 5 + y ^ 6 + y ^ 7 := by
  rw [ofByte_eq]
  simp (config := { decide := true }) [Fin.sum_univ_eight]

theorem ofByte_63 : AesField.ofByte 0x63 = 1 + y + y ^ 5 + y ^ 6 := by
  rw [ofByte_eq]
  simp (config := { decide := true }) [Fin.sum_univ_eight]

theorem ofByte_B5 : AesField.ofByte 0xB5 = 1 + y ^ 2 + y ^ 4 + y ^ 5 + y ^ 7 := by
  rw [ofByte_eq]
  simp (config := { decide := true }) [Fin.sum_univ_eight]

/-! Multiplication: `{57} · {83} = {c1}`, as the record states. -/

example : aesFieldMultiplication (AesField.ofByte 0x57) (AesField.ofByte 0x83) =
    AesField.ofByte 0xC1 := by
  rw [aesFieldMultiplication, LinearMap.mul_apply', ofByte_57, ofByte_83, ofByte_C1]
  linear_combination ((2) + (2) * y + y ^ 3 + y ^ 5) * y_pow_eight + (1 + (3) * y + (2) * y ^ 2 + (2) * y ^ 3 + (3) * y ^ 4 + (2) * y ^ 5 + y ^ 6 + y ^ 7) * two_eq_zero

/-! Squaring: the coordinates of the square of `{53}` are those of `{b5}`. -/

example : (fun k => eval (fun i : Fin 8 => if Nat.testBit 0x53 i then (1 : ZMod 2) else 0)
      (aesFieldSquaring k)) =
    fun k : Fin 8 => if Nat.testBit 0xB5 k then (1 : ZMod 2) else 0 := by
  have hsq : AesField.ofByte 0x53 * AesField.ofByte 0x53 = AesField.ofByte 0xB5 := by
    rw [ofByte_53, ofByte_B5]
    linear_combination ((2) + (2) * y ^ 2 + y ^ 4) * y_pow_eight + (1 + (2) * y + y ^ 2 + (2) * y ^ 3 + (2) * y ^ 4 + (2) * y ^ 5 + (2) * y ^ 6 + y ^ 7) * two_eq_zero
  have hrepr : ⇑(AesField.basis.repr (AesField.ofByte 0x53)) =
      fun i : Fin 8 => if Nat.testBit 0x53 i then (1 : ZMod 2) else 0 :=
    funext (repr_ofByte 0x53)
  funext k
  have h := eval_diagonalPolynomial AesField.basis AesField.basis
    (LinearMap.mul (ZMod 2) AesField) (AesField.ofByte 0x53) k
  rw [hrepr, LinearMap.mul_apply', hsq, repr_ofByte] at h
  exact h

/-! The inverses `{53}⁻¹ = {ca}` and `{ca}⁻¹ = {53}`, as `254`-th powers. -/

theorem pow_254_53 : (1 + y + y ^ 4 + y ^ 6) ^ 254 = y + y ^ 3 + y ^ 6 + y ^ 7 := by
  have s1 : (1 + y + y ^ 4 + y ^ 6) ^ 2 = 1 + y ^ 2 + y ^ 4 + y ^ 5 + y ^ 7 := by
    linear_combination ((2) + (2) * y ^ 2 + y ^ 4) * y_pow_eight + (1 + (2) * y + y ^ 2 + (2) * y ^ 3 + (2) * y ^ 4 + (2) * y ^ 5 + (2) * y ^ 6 + y ^ 7) * two_eq_zero
  have s2 : (1 + y ^ 2 + y ^ 4 + y ^ 5 + y ^ 7) ^ 2 = y ^ 2 + y ^ 3 + y ^ 4 + y ^ 5 + y ^ 6 + y ^ 7 := by
    linear_combination ((3) + (5) * y + (2) * y ^ 2 + (2) * y ^ 3 + (2) * y ^ 4 + y ^ 6) * y_pow_eight + ((2) + (4) * y + (4) * y ^ 2 + (3) * y ^ 3 + (7) * y ^ 4 + (5) * y ^ 5 + (3) * y ^ 6 + (4) * y ^ 7) * two_eq_zero
  have s3 : (y ^ 2 + y ^ 3 + y ^ 4 + y ^ 5 + y ^ 6 + y ^ 7) ^ 2 = y + y ^ 2 + y ^ 4 := by
    linear_combination ((10) + (9) * y + (6) * y ^ 2 + (4) * y ^ 3 + (3) * y ^ 4 + (2) * y ^ 5 + y ^ 6) * y_pow_eight + ((5) + (9) * y + (7) * y ^ 2 + (10) * y ^ 3 + (13) * y ^ 4 + (11) * y ^ 5 + (8) * y ^ 6 + (6) * y ^ 7) * two_eq_zero
  have s4 : (y + y ^ 2 + y ^ 4) ^ 2 = 1 + y + y ^ 2 + y ^ 3 := by
    linear_combination (1) * y_pow_eight + (y ^ 3 + y ^ 4 + y ^ 5 + y ^ 6) * two_eq_zero
  have s5 : (1 + y + y ^ 2 + y ^ 3) ^ 2 = 1 + y ^ 2 + y ^ 4 + y ^ 6 := by
    linear_combination (0) * y_pow_eight + (y + y ^ 2 + (2) * y ^ 3 + y ^ 4 + y ^ 5) * two_eq_zero
  have s6 : (1 + y ^ 2 + y ^ 4 + y ^ 6) ^ 2 = 1 + y ^ 5 + y ^ 7 := by
    linear_combination ((4) + (2) * y ^ 2 + y ^ 4) * y_pow_eight + ((2) + (2) * y + (2) * y ^ 2 + (3) * y ^ 3 + (4) * y ^ 4 + y ^ 5 + (3) * y ^ 6) * two_eq_zero
  have s7 : (1 + y ^ 5 + y ^ 7) ^ 2 = 1 + y + y ^ 2 + y ^ 4 + y ^ 5 + y ^ 6 + y ^ 7 := by
    linear_combination ((2) + y + (2) * y ^ 2 + (2) * y ^ 4 + y ^ 6) * y_pow_eight + (1 + y + y ^ 2 + (2) * y ^ 3 + (2) * y ^ 4 + (3) * y ^ 5 + y ^ 6 + (2) * y ^ 7) * two_eq_zero
  have hp : (1 + y ^ 2 + y ^ 4 + y ^ 5 + y ^ 7) * (y ^ 2 + y ^ 3 + y ^ 4 + y ^ 5 + y ^ 6 + y ^ 7) * (y + y ^ 2 + y ^ 4) * (1 + y + y ^ 2 + y ^ 3) * (1 + y ^ 2 + y ^ 4 + y ^ 6) * (1 + y ^ 5 + y ^ 7) * (1 + y + y ^ 2 + y ^ 4 + y ^ 5 + y ^ 6 + y ^ 7) = y + y ^ 3 + y ^ 6 + y ^ 7 := by
    linear_combination ((448072) + (351359) * y + (275535) * y ^ 2 + (216059) * y ^ 3 + (169430) * y ^ 4 + (132859) * y ^ 5 + (104170) * y ^ 6 + (81683) * y ^ 7 + (64021) * y ^ 8 + (50182) * y ^ 9 + (39303) * y ^ 10 + (30764) * y ^ 11 + (24058) * y ^ 12 + (18768) * y ^ 13 + (14623) * y ^ 14 + (11335) * y ^ 15 + (8759) * y ^ 16 + (6718) * y ^ 17 + (5110) * y ^ 18 + (3853) * y ^ 19 + (2856) * y ^ 20 + (2094) * y ^ 21 + (1495) * y ^ 22 + (1048) * y ^ 23 + (712) * y ^ 24 + (466) * y ^ 25 + (296) * y ^ 26 + (175) * y ^ 27 + (100) * y ^ 28 + (51) * y ^ 29 + (24) * y ^ 30 + (10) * y ^ 31 + (3) * y ^ 32 + y ^ 33) * y_pow_eight + ((224036) + (399715) * y + (313447) * y ^ 2 + (469833) * y ^ 3 + (592462) * y ^ 4 + (464597) * y ^ 5 + (364323) * y ^ 6 + (285693) * y ^ 7) * two_eq_zero
  rw [pow_254, s1, s2, s3, s4, s5, s6, s7, hp]

theorem pow_254_CA : (y + y ^ 3 + y ^ 6 + y ^ 7) ^ 254 = 1 + y + y ^ 4 + y ^ 6 := by
  have s1 : (y + y ^ 3 + y ^ 6 + y ^ 7) ^ 2 = 1 + y ^ 2 + y ^ 4 + y ^ 5 + y ^ 6 := by
    linear_combination ((5) + (5) * y + (3) * y ^ 2 + y ^ 4 + (2) * y ^ 5 + y ^ 6) * y_pow_eight + ((2) + (5) * y + (4) * y ^ 2 + (4) * y ^ 3 + (6) * y ^ 4 + (5) * y ^ 5 + (3) * y ^ 6 + (2) * y ^ 7) * two_eq_zero
  have s2 : (1 + y ^ 2 + y ^ 4 + y ^ 5 + y ^ 6) ^ 2 = 1 + y ^ 2 + y ^ 3 + y ^ 6 + y ^ 7 := by
    linear_combination ((4) + (2) * y + (3) * y ^ 2 + (2) * y ^ 3 + y ^ 4) * y_pow_eight + ((2) + (3) * y + (3) * y ^ 2 + (4) * y ^ 3 + (6) * y ^ 4 + (4) * y ^ 5 + (4) * y ^ 6 + (2) * y ^ 7) * two_eq_zero
  have s3 : (1 + y ^ 2 + y ^ 3 + y ^ 6 + y ^ 7) ^ 2 = y ^ 5 + y ^ 6 := by
    linear_combination ((5) + (7) * y + (3) * y ^ 2 + y ^ 4 + (2) * y ^ 5 + y ^ 6) * y_pow_eight + ((3) + (6) * y + (6) * y ^ 2 + (5) * y ^ 3 + (7) * y ^ 4 + (7) * y ^ 5 + (4) * y ^ 6 + (2) * y ^ 7) * two_eq_zero
  have s4 : (y ^ 5 + y ^ 6) ^ 2 = 1 + y + y ^ 2 + y ^ 6 + y ^ 7 := by
    linear_combination (1 + y ^ 2 + (2) * y ^ 3 + y ^ 4) * y_pow_eight + ((2) * y ^ 3 + (2) * y ^ 4 + y ^ 5 + y ^ 6 + y ^ 7) * two_eq_zero
  have s5 : (1 + y + y ^ 2 + y ^ 6 + y ^ 7) ^ 2 = y ^ 2 + y ^ 5 := by
    linear_combination ((7) + (5) * y + y ^ 2 + y ^ 4 + (2) * y ^ 5 + y ^ 6) * y_pow_eight + ((4) + (7) * y + (4) * y ^ 2 + (5) * y ^ 3 + (7) * y ^ 4 + (4) * y ^ 5 + (3) * y ^ 6 + (3) * y ^ 7) * two_eq_zero
  have s6 : (y ^ 2 + y ^ 5) ^ 2 = y ^ 2 + y ^ 3 + y ^ 4 + y ^ 5 + y ^ 6 := by
    linear_combination (y ^ 2) * y_pow_eight + (y ^ 7) * two_eq_zero
  have s7 : (y ^ 2 + y ^ 3 + y ^ 4 + y ^ 5 + y ^ 6) ^ 2 = y ^ 2 + y ^ 3 + y ^ 7 := by
    linear_combination ((6) + (4) * y + (3) * y ^ 2 + (2) * y ^ 3 + y ^ 4) * y_pow_eight + ((3) + (5) * y + (3) * y ^ 2 + (5) * y ^ 3 + (7) * y ^ 4 + (5) * y ^ 5 + (4) * y ^ 6 + (3) * y ^ 7) * two_eq_zero
  have hp : (1 + y ^ 2 + y ^ 4 + y ^ 5 + y ^ 6) * (1 + y ^ 2 + y ^ 3 + y ^ 6 + y ^ 7) * (y ^ 5 + y ^ 6) * (1 + y + y ^ 2 + y ^ 6 + y ^ 7) * (y ^ 2 + y ^ 5) * (y ^ 2 + y ^ 3 + y ^ 4 + y ^ 5 + y ^ 6) * (y ^ 2 + y ^ 3 + y ^ 7) = 1 + y + y ^ 4 + y ^ 6 := by
    linear_combination ((334473) + (262430) * y + (205744) * y ^ 2 + (161223) * y ^ 3 + (126459) * y ^ 4 + (99259) * y ^ 5 + (77815) * y ^ 6 + (60947) * y ^ 7 + (47808) * y ^ 8 + (37548) * y ^ 9 + (29434) * y ^ 10 + (23033) * y ^ 11 + (18066) * y ^ 12 + (14201) * y ^ 13 + (11126) * y ^ 14 + (8684) * y ^ 15 + (6795) * y ^ 16 + (5332) * y ^ 17 + (4156) * y ^ 18 + (3211) * y ^ 19 + (2483) * y ^ 20 + (1924) * y ^ 21 + (1470) * y ^ 22 + (1099) * y ^ 23 + (818) * y ^ 24 + (610) * y ^ 25 + (444) * y ^ 26 + (309) * y ^ 27 + (212) * y ^ 28 + (147) * y ^ 29 + (97) * y ^ 30 + (57) * y ^ 31 + (32) * y ^ 32 + (20) * y ^ 33 + (12) * y ^ 34 + (5) * y ^ 35 + y ^ 36) * y_pow_eight + ((167236) + (298451) * y + (234087) * y ^ 2 + (350720) * y ^ 3 + (442292) * y ^ 4 + (346946) * y ^ 5 + (272020) * y ^ 6 + (213222) * y ^ 7) * two_eq_zero
  rw [pow_254, s1, s2, s3, s4, s5, s6, s7, hp]

/-! The S-box on the test vectors of FIPS 197: `S({00}) = {63}` and `S({53}) = {ed}`. -/

example : aesSBox (AesField.ofByte 0x00) = AesField.ofByte 0x63 := by
  simp only [aesSBox, ofByte_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    map_zero, Finsupp.coe_zero, Pi.zero_apply, repr_ofByte, zero_add]
  rw [AesField.ofByte]

example : aesSBox (AesField.ofByte 0x53) = AesField.ofByte 0xED := by
  have hinv : AesField.ofByte 0x53 ^ 254 = AesField.ofByte 0xCA := by
    rw [ofByte_53, ofByte_CA]
    exact pow_254_53
  simp only [aesSBox, hinv, repr_ofByte]
  rw [AesField.ofByte]
  congr 1
  funext i
  fin_cases i <;> decide

/-! The inverse S-box undoes the S-box on the same bytes. -/

example : aesInverseSBox (AesField.ofByte 0x63) = AesField.ofByte 0x00 := by
  have h : (AesField.basis.equivFun.symm fun i : Fin 8 =>
      (if Nat.testBit 0x63 ↑(i + 2) then 1 else 0) + (if Nat.testBit 0x63 ↑(i + 5) then 1 else 0) +
        (if Nat.testBit 0x63 ↑(i + 7) then 1 else 0) + (if Nat.testBit 0x05 ↑i then 1 else 0)) =
      AesField.ofByte 0x00 := by
    rw [AesField.ofByte]
    congr 1
    funext i
    fin_cases i <;> decide
  simp only [aesInverseSBox, repr_ofByte]
  rw [h, ofByte_zero, zero_pow (by norm_num)]

example : aesInverseSBox (AesField.ofByte 0xED) = AesField.ofByte 0x53 := by
  have h : (AesField.basis.equivFun.symm fun i : Fin 8 =>
      (if Nat.testBit 0xED ↑(i + 2) then 1 else 0) + (if Nat.testBit 0xED ↑(i + 5) then 1 else 0) +
        (if Nat.testBit 0xED ↑(i + 7) then 1 else 0) + (if Nat.testBit 0x05 ↑i then 1 else 0)) =
      AesField.ofByte 0xCA := by
    rw [AesField.ofByte]
    congr 1
    funext i
    fin_cases i <;> decide
  simp only [aesInverseSBox, repr_ofByte]
  rw [h, ofByte_CA, ofByte_53]
  exact pow_254_CA

/-! The inverse. The bytes of `y^m` for `m < 15`, computed outside Lean by reducing modulo
`y^8 + y^4 + y^3 + y + 1`, give the multiplication table, and with it the matrix `L_a` of
multiplication by `a`. The inverse is the rational map `a ↦ adj(L_a) e₀ / det(L_a)`; at
`a = {53}` its denominator does not vanish and its value is `{ca}`, the inverse of FIPS 197. -/

/-- The bytes of `y^m` for `m < 15`. -/
def powBytes : List ℕ := [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1B, 0x36, 0x6C, 0xD8, 0xAB, 0x4D, 0x9A]

theorem y_pow_0 : y ^ 0 = AesField.ofByte 0x01 := by
  rw [ofByte_eq]
  simp (config := { decide := true }) [Fin.sum_univ_eight]

theorem y_pow_1 : y ^ 1 = AesField.ofByte 0x02 := by
  rw [ofByte_eq]
  simp (config := { decide := true }) [Fin.sum_univ_eight]

theorem y_pow_2 : y ^ 2 = AesField.ofByte 0x04 := by
  rw [ofByte_eq]
  simp (config := { decide := true }) [Fin.sum_univ_eight]

theorem y_pow_3 : y ^ 3 = AesField.ofByte 0x08 := by
  rw [ofByte_eq]
  simp (config := { decide := true }) [Fin.sum_univ_eight]

theorem y_pow_4 : y ^ 4 = AesField.ofByte 0x10 := by
  rw [ofByte_eq]
  simp (config := { decide := true }) [Fin.sum_univ_eight]

theorem y_pow_5 : y ^ 5 = AesField.ofByte 0x20 := by
  rw [ofByte_eq]
  simp (config := { decide := true }) [Fin.sum_univ_eight]

theorem y_pow_6 : y ^ 6 = AesField.ofByte 0x40 := by
  rw [ofByte_eq]
  simp (config := { decide := true }) [Fin.sum_univ_eight]

theorem y_pow_7 : y ^ 7 = AesField.ofByte 0x80 := by
  rw [ofByte_eq]
  simp (config := { decide := true }) [Fin.sum_univ_eight]

theorem y_pow_8 : y ^ 8 = AesField.ofByte 0x1B := by
  rw [ofByte_eq]
  simp (config := { decide := true }) [Fin.sum_univ_eight]
  linear_combination (1) * y_pow_eight + (0) * two_eq_zero

theorem y_pow_9 : y ^ 9 = AesField.ofByte 0x36 := by
  rw [ofByte_eq]
  simp (config := { decide := true }) [Fin.sum_univ_eight]
  linear_combination (y) * y_pow_eight + (0) * two_eq_zero

theorem y_pow_10 : y ^ 10 = AesField.ofByte 0x6C := by
  rw [ofByte_eq]
  simp (config := { decide := true }) [Fin.sum_univ_eight]
  linear_combination (y ^ 2) * y_pow_eight + (0) * two_eq_zero

theorem y_pow_11 : y ^ 11 = AesField.ofByte 0xD8 := by
  rw [ofByte_eq]
  simp (config := { decide := true }) [Fin.sum_univ_eight]
  linear_combination (y ^ 3) * y_pow_eight + (0) * two_eq_zero

theorem y_pow_12 : y ^ 12 = AesField.ofByte 0xAB := by
  rw [ofByte_eq]
  simp (config := { decide := true }) [Fin.sum_univ_eight]
  linear_combination (1 + y ^ 4) * y_pow_eight + (y ^ 4) * two_eq_zero

theorem y_pow_13 : y ^ 13 = AesField.ofByte 0x4D := by
  rw [ofByte_eq]
  simp (config := { decide := true }) [Fin.sum_univ_eight]
  linear_combination (1 + y + y ^ 5) * y_pow_eight + (y + y ^ 4 + y ^ 5) * two_eq_zero

theorem y_pow_14 : y ^ 14 = AesField.ofByte 0x9A := by
  rw [ofByte_eq]
  simp (config := { decide := true }) [Fin.sum_univ_eight]
  linear_combination (y + y ^ 2 + y ^ 6) * y_pow_eight + (y ^ 2 + y ^ 5 + y ^ 6) * two_eq_zero

theorem y_pow (m : ℕ) (hm : m < 15) : y ^ m = AesField.ofByte (powBytes.getD m 0) := by
  interval_cases m
  exacts [y_pow_0, y_pow_1, y_pow_2, y_pow_3, y_pow_4, y_pow_5, y_pow_6, y_pow_7, y_pow_8, y_pow_9, y_pow_10, y_pow_11, y_pow_12, y_pow_13, y_pow_14]

/-- The multiplication table of the AES field: the coordinates of `y^i y^j = y^(i+j)`. -/
def table : Tensor 8 8 8 (ZMod 2) :=
  fun i j o => if Nat.testBit (powBytes.getD (i + j) 0) o then 1 else 0

theorem structureTensor_eq : structureTensor AesField.basis = table := by
  funext i j o
  rw [structureTensor_apply, basis_apply, basis_apply, ← pow_add, y_pow _ (by omega), repr_ofByte]
  rfl

/-- The bits of a byte. -/
def bits (b : ℕ) : Fin 8 → ZMod 2 := fun i => if Nat.testBit b i then 1 else 0

/-- The matrix of multiplication by the element with coordinates `a`. -/
def mulMatrix (a : Fin 8 → ZMod 2) : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  Matrix.of fun o j => ∑ i, table i j o * a i

example :
    let P : Matrix (Fin 8) (Fin 8) (MvPolynomial (Fin 8) (ZMod 2)) :=
      Matrix.of fun o j => ∑ i, C (structureTensor AesField.basis i j o) * X i
    let N := Matrix.mulVec P.adjugate fun o => C (AesField.basis.repr 1 o)
    (∀ k, aesFieldInverse k = algebraMap _ (StraightLine.Division.RatFun 8 (ZMod 2)) (N k) /
        algebraMap _ _ P.det) ∧
      eval (bits 0x53) P.det ≠ 0 ∧
      ∀ k, eval (bits 0x53) (N k) = eval (bits 0x53) P.det * bits 0xCA k := by
  intro P N
  have hone : (fun o => AesField.basis.repr 1 o) = bits 0x01 := by
    funext o
    rw [show (1 : AesField) = AesField.ofByte 0x01 by rw [← y_pow_0, pow_zero], repr_ofByte]
    rfl
  have hL : P.map (eval (bits 0x53)) = mulMatrix (bits 0x53) := by
    ext o j
    simp [P, mulMatrix, structureTensor_eq, mul_comm]
  have hLL' : mulMatrix (bits 0x53) * mulMatrix (bits 0xCA) = 1 := by decide
  have hL'L : mulMatrix (bits 0xCA) * mulMatrix (bits 0x53) = 1 := by decide
  have hcol : Matrix.mulVec (mulMatrix (bits 0xCA)) (bits 0x01) = bits 0xCA := by decide
  have hdet : (mulMatrix (bits 0x53)).det ≠ 0 := fun h => by
    have := congrArg Matrix.det hLL'
    rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hadj : (mulMatrix (bits 0x53)).adjugate =
      (mulMatrix (bits 0x53)).det • mulMatrix (bits 0xCA) := by
    calc (mulMatrix (bits 0x53)).adjugate
        = mulMatrix (bits 0xCA) * mulMatrix (bits 0x53) * (mulMatrix (bits 0x53)).adjugate := by
          rw [hL'L, Matrix.one_mul]
      _ = mulMatrix (bits 0xCA) * (mulMatrix (bits 0x53) * (mulMatrix (bits 0x53)).adjugate) :=
          Matrix.mul_assoc _ _ _
      _ = _ := by rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  refine ⟨fun k => ?_, ?_, fun k => ?_⟩
  · have hM : (Matrix.of fun o j => ∑ i, algebraMap (ZMod 2) (StraightLine.Division.RatFun 8 (ZMod 2))
          (structureTensor AesField.basis i j o) * StraightLine.Division.vars 8 (ZMod 2) i) =
        P.map (algebraMap _ (StraightLine.Division.RatFun 8 (ZMod 2))) := by
      ext o j
      simp [P, StraightLine.Division.vars, IsScalarTower.algebraMap_apply (ZMod 2)
        (MvPolynomial (Fin 8) (ZMod 2)) (StraightLine.Division.RatFun 8 (ZMod 2))]
    have hv : (fun o => algebraMap (ZMod 2) (StraightLine.Division.RatFun 8 (ZMod 2))
          (AesField.basis.repr 1 o)) =
        algebraMap (MvPolynomial (Fin 8) (ZMod 2)) (StraightLine.Division.RatFun 8 (ZMod 2)) ∘
          fun o => C (AesField.basis.repr 1 o) := by
      funext o
      simp [IsScalarTower.algebraMap_apply (ZMod 2) (MvPolynomial (Fin 8) (ZMod 2))
        (StraightLine.Division.RatFun 8 (ZMod 2))]
    simp only [aesFieldInverse, inverseRational]
    rw [hM, Matrix.inv_def, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.map_adjugate,
      Ring.inverse_eq_inv', Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hv,
      RingHom.mapMatrix_apply, ← RingHom.map_mulVec, div_eq_inv_mul]
  · rw [RingHom.map_det, RingHom.mapMatrix_apply, hL]
    exact hdet
  · have e1 : eval (bits 0x53) (N k) =
        Matrix.mulVec (P.map (eval (bits 0x53))).adjugate (bits 0x01) k := by
      simp only [N]
      rw [RingHom.map_mulVec, ← RingHom.mapMatrix_apply, RingHom.map_adjugate,
        RingHom.mapMatrix_apply]
      congr 2
      funext o
      simp [hone]
    rw [e1, hL, hadj, Matrix.smul_mulVec, hcol, RingHom.map_det, RingHom.mapMatrix_apply, hL]
    rfl

end Catalogue.Tests.AesField
