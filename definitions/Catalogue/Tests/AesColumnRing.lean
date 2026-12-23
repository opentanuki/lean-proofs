import Catalogue.AesColumnRing

/-! Checks of the AES column ring definitions against the records O000376, M001355, M001356, and
M001357: the order of the basis `y^a x^b`, the coordinates of a column, a product of two columns
from the record's formula `r_k = ∑ i, s_i • t_{(k - i) mod 4}` computed outside Lean, and the
example of FIPS 197 (Appendix B, first round), in which MixColumns takes the columns
`{d4}{bf}{5d}{30}` and `{e0}{b4}{52}{ae}` to `{04}{66}{81}{e5}` and `{e0}{cb}{19}{9a}`, and
InvMixColumns takes them back. Byte products are checked by computing with the bits of natural
numbers (`bitsEval_mulModBits`). -/

namespace Catalogue.Tests.AesColumnRing

open Catalogue OpenTanuki Module

/-- The generator `y` of the AES field. -/
noncomputable abbrev y : AesField := AdjoinRoot.root _

/-- The class `x` of the variable of the column ring. -/
noncomputable abbrev x : AesColumnRing := AdjoinRoot.root _

theorem two_eq_zero : (2 : AesField) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 2) AesField) 2, show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl,
    map_zero]

theorem y_pow_eight : y ^ 8 = y ^ 4 + y ^ 3 + y + 1 := by
  have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 8 + Polynomial.X ^ 4 + Polynomial.X ^ 3 +
    Polynomial.X + 1 : Polynomial (ZMod 2))
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_one] at h
  linear_combination h - (y ^ 4 + y ^ 3 + y + 1) * two_eq_zero

theorem x_four : x ^ 4 = 1 := by
  have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 4 + 1 : Polynomial AesField)
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_one] at h
  have h2 : (2 : AesColumnRing) = 0 := by
    rw [← map_ofNat (AdjoinRoot.of _) 2, two_eq_zero, map_zero]
  linear_combination h - h2

theorem bits_mask : bitsEval y 0x11b = 0 := by
  rw [show 0x11b = 2 ^ 8 * 1 + 0x1b by norm_num, bitsEval_two_pow_mul_add y 8 1 0x1b (by norm_num),
    bitsEval_one, bitsEval_eq_sum y 5 0x1b (by norm_num)]
  simp (config := { decide := true }) [Finset.sum_range_succ]
  linear_combination y_pow_eight + (y ^ 4 + y ^ 3 + y + 1) * two_eq_zero

theorem ofByte_eq (k : ℕ) (hk : k < 256) : AesField.ofByte k = bitsEval y k :=
  (bitsEval_eq_equivFun_symm AesField.basis y (fun i => monicQuotientBasis_apply _ _ _ _ i) k
    hk).symm

theorem bytes_mul (a b : ℕ) (ha : a < 256) :
    bitsEval y a * bitsEval y b = bitsEval y (mulModBits 8 0x11b 8 a b) := by
  rw [bitsEval_mulModBits y two_eq_zero 8 0x11b bits_mask, Nat.mod_eq_of_lt (by simpa using ha)]

/-- The column `∑ S_b x^b` with entries `S_b` in the AES field. -/
noncomputable def colOf (S : Fin 4 → AesField) : AesColumnRing :=
  AdjoinRoot.of _ (S 0) + AdjoinRoot.of _ (S 1) * x + AdjoinRoot.of _ (S 2) * x ^ 2 +
    AdjoinRoot.of _ (S 3) * x ^ 3

theorem ofBytes_eq (s : Fin 4 → ℕ) (hs : ∀ b, s b < 256) :
    AesColumnRing.ofBytes s = colOf fun b => bitsEval y (s b) := by
  rw [AesColumnRing.ofBytes, Basis.equivFun_symm_apply, Fin.sum_univ_four, colOf]
  simp only [AesColumnRing.columnBasis, monicQuotientBasis_apply, Algebra.smul_def,
    AdjoinRoot.algebraMap_eq, ofByte_eq _ (hs _)]
  simp

/-- The product of two columns: `r_k = ∑ i, S_i T_{(k - i) mod 4}`. -/
theorem colOf_mul (S T : Fin 4 → AesField) :
    colOf S * colOf T = colOf fun k => ∑ i, S i * T (k - i) := by
  simp only [colOf, Fin.sum_univ_four, map_add, map_mul]
  have h : ∀ k i : Fin 4, k - i = k + (4 - i : Fin 4) := fun k i => by rw [sub_eq_add_neg]; rfl
  simp only [show (0 : Fin 4) - 0 = 0 from rfl, show (0 : Fin 4) - 1 = 3 from rfl,
    show (0 : Fin 4) - 2 = 2 from rfl, show (0 : Fin 4) - 3 = 1 from rfl,
    show (1 : Fin 4) - 0 = 1 from rfl, show (1 : Fin 4) - 1 = 0 from rfl,
    show (1 : Fin 4) - 2 = 3 from rfl, show (1 : Fin 4) - 3 = 2 from rfl,
    show (2 : Fin 4) - 0 = 2 from rfl, show (2 : Fin 4) - 1 = 1 from rfl,
    show (2 : Fin 4) - 2 = 0 from rfl, show (2 : Fin 4) - 3 = 3 from rfl,
    show (3 : Fin 4) - 0 = 3 from rfl, show (3 : Fin 4) - 1 = 2 from rfl,
    show (3 : Fin 4) - 2 = 1 from rfl, show (3 : Fin 4) - 3 = 0 from rfl]
  linear_combination (AdjoinRoot.of _ (S 1) * AdjoinRoot.of _ (T 3) +
    AdjoinRoot.of _ (S 2) * AdjoinRoot.of _ (T 2) + AdjoinRoot.of _ (S 3) * AdjoinRoot.of _ (T 1) +
    (AdjoinRoot.of _ (S 2) * AdjoinRoot.of _ (T 3) +
      AdjoinRoot.of _ (S 3) * AdjoinRoot.of _ (T 2)) *
      x + AdjoinRoot.of _ (S 3) * AdjoinRoot.of _ (T 3) * x ^ 2) * x_four

/-- The byte product of two columns, computed on natural numbers. -/
def colMulBits (s t : Fin 4 → ℕ) (k : Fin 4) : ℕ :=
  mulModBits 8 0x11b 8 (s 0) (t k) ^^^ mulModBits 8 0x11b 8 (s 1) (t (k - 1)) ^^^
    mulModBits 8 0x11b 8 (s 2) (t (k - 2)) ^^^ mulModBits 8 0x11b 8 (s 3) (t (k - 3))

theorem ofBytes_mul (s t : Fin 4 → ℕ) (hs : ∀ b, s b < 256) (ht : ∀ b, t b < 256)
    (hr : ∀ b, colMulBits s t b < 256) :
    AesColumnRing.ofBytes s * AesColumnRing.ofBytes t =
      AesColumnRing.ofBytes (colMulBits s t) := by
  rw [ofBytes_eq s hs, ofBytes_eq t ht, ofBytes_eq _ hr, colOf_mul]
  congr 1
  funext k
  simp only [Fin.sum_univ_four, sub_zero, colMulBits, bitsEval_xor y two_eq_zero,
    bytes_mul _ _ (hs _)]

/-- The basis element of index `8b + a` is `y^a x^b`. -/
theorem bas (a : Fin 8) (b : Fin 4) :
    AesColumnRing.basis (finProdFinEquiv (b, a)) = AdjoinRoot.of _ (y ^ (a : ℕ)) * x ^ (b : ℕ) := by
  rw [AesColumnRing.basis_apply, Algebra.smul_def, AdjoinRoot.algebraMap_eq, AesField.basis,
    monicQuotientBasis_apply, AesColumnRing.columnBasis, monicQuotientBasis_apply]

/-! The column `{57}{83}{01}{ff}` has coordinate `1` at index `8·1 + 7` (the bit `y^7` of `{83}`)
and `0` at index `8·1 + 2`. -/

theorem repr_col (b : Fin 4) (a : Fin 8) :
    AesColumnRing.basis.repr (AesColumnRing.ofBytes ![0x57, 0x83, 0x01, 0xff])
      (finProdFinEquiv (b, a)) = if (![0x57, 0x83, 0x01, 0xff] b).testBit a then 1 else 0 := by
  rw [AesColumnRing.basis_repr, AesColumnRing.ofBytes,
    ← Basis.equivFun_apply (b := AesColumnRing.columnBasis),
    LinearEquiv.apply_symm_apply, AesField.ofByte, ← Basis.equivFun_apply,
    LinearEquiv.apply_symm_apply]

example : AesColumnRing.basis.repr (AesColumnRing.ofBytes ![0x57, 0x83, 0x01, 0xff]) 15 = 1 := by
  rw [show (15 : Fin 32) = finProdFinEquiv ((1 : Fin 4), (7 : Fin 8)) from rfl, repr_col]
  decide

example : AesColumnRing.basis.repr (AesColumnRing.ofBytes ![0x57, 0x83, 0x01, 0xff]) 10 = 0 := by
  rw [show (10 : Fin 32) = finProdFinEquiv ((1 : Fin 4), (2 : Fin 8)) from rfl, repr_col]
  decide

/-! A product of basis elements: `x^3 · x = x^4 = 1`. -/

/-- The index of `y^a x^b` is `8b + a`. -/
example : (finProdFinEquiv ((2 : Fin 4), (7 : Fin 8)) : ℕ) = 23 ∧
    (finProdFinEquiv ((3 : Fin 4), (1 : Fin 8)) : ℕ) = 25 := ⟨rfl, rfl⟩

example : AesColumnRing.basis (finProdFinEquiv ((3 : Fin 4), (0 : Fin 8))) *
    AesColumnRing.basis (finProdFinEquiv ((1 : Fin 4), (0 : Fin 8))) =
      AesColumnRing.basis (finProdFinEquiv ((0 : Fin 4), (0 : Fin 8))) := by
  rw [bas, bas, bas]
  simp only [Fin.val_zero, pow_zero, map_one, one_mul]
  rw [show ((3 : Fin 4) : ℕ) = 3 from rfl, show ((1 : Fin 4) : ℕ) = 1 from rfl, ← pow_add]
  exact x_four

/-! A product of two columns: `{57}{83}{01}{ff} · {13}{00}{c1}{2a} = {9d}{79}{ee}{52}`. -/

example : aesColumnRingMultiplication (AesColumnRing.ofBytes ![0x57, 0x83, 0x01, 0xff])
    (AesColumnRing.ofBytes ![0x13, 0x00, 0xc1, 0x2a]) =
      AesColumnRing.ofBytes ![0x9d, 0x79, 0xee, 0x52] := by
  rw [aesColumnRingMultiplication, LinearMap.mul_apply',
    ofBytes_mul _ _ (by decide) (by decide) (by decide)]
  congr 1
  funext k
  revert k
  decide

/-! MixColumns and InvMixColumns on the columns of FIPS 197, Appendix B. -/

example : aesMixColumns (AesColumnRing.ofBytes ![0xd4, 0xbf, 0x5d, 0x30]) =
    AesColumnRing.ofBytes ![0x04, 0x66, 0x81, 0xe5] := by
  rw [aesMixColumns, LinearMap.mulLeft_apply, ofBytes_mul _ _ (by decide) (by decide) (by decide)]
  congr 1
  funext k
  revert k
  decide

example : aesMixColumns (AesColumnRing.ofBytes ![0xe0, 0xb4, 0x52, 0xae]) =
    AesColumnRing.ofBytes ![0xe0, 0xcb, 0x19, 0x9a] := by
  rw [aesMixColumns, LinearMap.mulLeft_apply, ofBytes_mul _ _ (by decide) (by decide) (by decide)]
  congr 1
  funext k
  revert k
  decide

example : aesInverseMixColumns (AesColumnRing.ofBytes ![0x04, 0x66, 0x81, 0xe5]) =
    AesColumnRing.ofBytes ![0xd4, 0xbf, 0x5d, 0x30] := by
  rw [aesInverseMixColumns, LinearMap.mulLeft_apply,
    ofBytes_mul _ _ (by decide) (by decide) (by decide)]
  congr 1
  funext k
  revert k
  decide

example : aesInverseMixColumns (AesColumnRing.ofBytes ![0xe0, 0xcb, 0x19, 0x9a]) =
    AesColumnRing.ofBytes ![0xe0, 0xb4, 0x52, 0xae] := by
  rw [aesInverseMixColumns, LinearMap.mulLeft_apply,
    ofBytes_mul _ _ (by decide) (by decide) (by decide)]
  congr 1
  funext k
  revert k
  decide

end Catalogue.Tests.AesColumnRing
