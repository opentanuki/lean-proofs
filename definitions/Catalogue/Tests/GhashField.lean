import Catalogue.GhashField

/-! Checks of the GHASH definitions against the records O000377, M001358, M001359, and M001360,
with the vectors of test case 2 of the Galois/Counter Mode (McGrew and Viega; SP 800-38D):
`H = 66e94bd4ef8a2c3b884cfa59ca342b2e`, the ciphertext block
`C = 0388dace60b6a392f328c2b971b2fe78`, the length block `L = 00⋯0080`, the product
`C • H = 5e2ec746917062882c85b0685353deb7`, and `GHASH_H(C, L) = f38cbb1ad69223dcc3457ae5b6b0f885`.
These values, the square `H^2 = a569901bb4b18906f5059d24465c904d`, and the bit-reversed forms of
the blocks below were computed outside Lean from the record's conventions. Products are checked by
computing with the bits of natural numbers (`bitsEval_mulModBits`), where the natural number `M`
stands for `∑ M_i y^i` and is the bit reversal of the block. -/

namespace Catalogue.Tests.GhashField

open Catalogue OpenTanuki MvPolynomial Module

/-- The generator `y` of the GHASH field. -/
noncomputable abbrev y : GhashField := AdjoinRoot.root _

theorem two_eq_zero : (2 : GhashField) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 2) GhashField) 2, show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl,
    map_zero]

theorem y_rel : y ^ 128 = y ^ 7 + y ^ 2 + y + 1 := by
  have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 128 + Polynomial.X ^ 7 + Polynomial.X ^ 2 +
    Polynomial.X + 1 : Polynomial (ZMod 2))
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_one] at h
  linear_combination h - (y ^ 7 + y ^ 2 + y + 1) * two_eq_zero

theorem basis_apply (i : Fin 128) : GhashField.basis i = y ^ (i : ℕ) :=
  monicQuotientBasis_apply _ _ _ _ i

theorem bits_mask : bitsEval y (2 ^ 128 * 1 + 0x87) = 0 := by
  rw [bitsEval_two_pow_mul_add y 128 1 0x87 (by norm_num), bitsEval_one,
    bitsEval_eq_sum y 8 0x87 (by norm_num)]
  simp (config := { decide := true }) [Finset.sum_range_succ]
  linear_combination y_rel + (1 + y + y ^ 2 + y ^ 7) * two_eq_zero

theorem ofBlock_eq (N M : ℕ) (hM : M < 2 ^ 128)
    (h : ∀ i : Fin 128, M.testBit i = N.testBit (127 - i)) :
    GhashField.ofBlock N = bitsEval y M := by
  rw [bitsEval_eq_equivFun_symm GhashField.basis y basis_apply M hM, GhashField.ofBlock]
  congr 1
  funext i
  rw [h i]

theorem mul_bits (a b : ℕ) (ha : a < 2 ^ 128) :
    bitsEval y a * bitsEval y b = bitsEval y (mulModBits 128 (2 ^ 128 * 1 + 0x87) 128 a b) := by
  rw [bitsEval_mulModBits y two_eq_zero _ _ bits_mask, Nat.mod_eq_of_lt ha]

theorem repr_ofBlock (N : ℕ) (i : Fin 128) :
    GhashField.basis.repr (GhashField.ofBlock N) i = if N.testBit (127 - i) then 1 else 0 := by
  rw [GhashField.ofBlock, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

/-- `H` and its bit reversal. -/
theorem blockH : GhashField.ofBlock 0x66e94bd4ef8a2c3b884cfa59ca342b2e =
    bitsEval y 0x74d42c539a5f3211dc3451f72bd29766 :=
  ofBlock_eq _ _ (by norm_num) (by decide)

/-- `C` and its bit reversal. -/
theorem blockC : GhashField.ofBlock 0x0388dace60b6a392f328c2b971b2fe78 =
    bitsEval y 0x1e7f4d8e9d4314cf49c56d06735b11c0 :=
  ofBlock_eq _ _ (by norm_num) (by decide)

/-- `L` and its bit reversal. -/
theorem blockL : GhashField.ofBlock 0x80 = bitsEval y 0x1000000000000000000000000000000 :=
  ofBlock_eq _ _ (by norm_num) (by decide)

/-! Products of basis elements: `y^64 y^64 = y^128 = y^7 + y^2 + y + 1`. -/

example : GhashField.basis 64 * GhashField.basis 64 =
    GhashField.basis 7 + GhashField.basis 2 + GhashField.basis 1 + GhashField.basis 0 := by
  simp only [basis_apply]
  rw [← pow_add]
  exact y_rel.trans (by simp)

/-! Multiplication: `C • H = 5e2ec746917062882c85b0685353deb7`. -/

example : ghashFieldMultiplication (GhashField.ofBlock 0x0388dace60b6a392f328c2b971b2fe78)
    (GhashField.ofBlock 0x66e94bd4ef8a2c3b884cfa59ca342b2e) =
      GhashField.ofBlock 0x5e2ec746917062882c85b0685353deb7 := by
  rw [ghashFieldMultiplication, LinearMap.mul_apply', blockC, blockH, mul_bits _ _ (by norm_num),
    ofBlock_eq _ 0xed7bcaca160da13411460e8962e3747a (by norm_num) (by decide)]
  exact congrArg (bitsEval y) (by decide +kernel)

/-! Squaring: the coordinates of `H^2` are those of the block
`a569901bb4b18906f5059d24465c904d`. -/

example : (fun k => eval (GhashField.basis.repr (GhashField.ofBlock
      0x66e94bd4ef8a2c3b884cfa59ca342b2e)) (ghashFieldSquaring k)) =
    fun k : Fin 128 =>
      (if Nat.testBit 0xa569901bb4b18906f5059d24465c904d (127 - k) then 1 else 0 : ZMod 2) := by
  funext k
  rw [ghashFieldSquaring, eval_diagonalPolynomial, LinearMap.mul_apply', ← repr_ofBlock]
  refine congrArg (fun z => GhashField.basis.repr z k) ?_
  rw [blockH, mul_bits _ _ (by norm_num),
    ofBlock_eq _ 0xb2093a6224b9a0af60918d2dd80996a5 (by norm_num) (by decide)]
  exact congrArg (bitsEval y) (by decide +kernel)

/-! GHASH with two blocks: `GHASH_H(C, L) = C H^2 + L H = f38cbb1ad69223dcc3457ae5b6b0f885`. -/

/-- The bits of `H`, then of `C`, then of `L`. -/
noncomputable def point : Fin (128 + 2 * 128) → ZMod 2 :=
  Fin.append (GhashField.basis.repr (GhashField.ofBlock 0x66e94bd4ef8a2c3b884cfa59ca342b2e))
    fun k => GhashField.basis.repr
      (![GhashField.ofBlock 0x0388dace60b6a392f328c2b971b2fe78, GhashField.ofBlock 0x80]
        (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2

example : (fun o => aeval point (ghash 2 o)) =
    fun o : Fin 128 =>
      (if Nat.testBit 0xf38cbb1ad69223dcc3457ae5b6b0f885 (127 - o) then 1 else 0 : ZMod 2) := by
  funext o
  rw [aeval_ghash 2 point (GhashField.ofBlock 0x66e94bd4ef8a2c3b884cfa59ca342b2e)
    ![GhashField.ofBlock 0x0388dace60b6a392f328c2b971b2fe78, GhashField.ofBlock 0x80]
    (fun j => by simp [point]) (fun i j => by simp [point]), ← repr_ofBlock]
  refine congrArg (fun z => GhashField.basis.repr z o) ?_
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero,
    Fin.val_one, Nat.sub_zero, show 2 - 1 = 1 from rfl, pow_one, pow_two]
  rw [blockC, blockH, blockL, mul_bits _ _ (by norm_num), mul_bits _ _ (by norm_num),
    mul_bits _ _ (by norm_num), ← bitsEval_xor y two_eq_zero,
    ofBlock_eq _ 0xa11f0d6da75ea2c33bc4496b58dd31cf (by norm_num) (by decide)]
  exact congrArg (bitsEval y) (by decide +kernel)

end Catalogue.Tests.GhashField
