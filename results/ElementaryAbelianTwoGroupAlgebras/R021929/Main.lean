import Catalogue.ElementaryAbelian2GroupAlgebras
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Tensor.Kronecker
import OpenTanuki.Tensor.Transform
import OpenTanuki.Standard.Convolution
import Mathlib.Data.Nat.Bitwise

namespace ElementaryAbelianTwoGroupAlgebras.R021929
open OpenTanuki Catalogue Module

/-- Appending the bits `a, b < 2` to `u, v` commutes with the bitwise exclusive or. -/
theorem xor_add_two_mul (a b u v : ℕ) (ha : a < 2) (hb : b < 2) :
    (a + 2 * u) ^^^ (b + 2 * v) = (a ^^^ b) + 2 * (u ^^^ v) := by
  have key := Nat.xor_bit (decide (a = 1)) u (decide (b = 1)) v
  simp only [Nat.bit_val] at key
  rw [add_comm a, add_comm b, add_comm (a ^^^ b)]
  interval_cases a <;> interval_cases b <;> simpa using key

/-- Dyadic convolution of length `2 ^ (n + 1)` is the Kronecker product of those of lengths
`2 ^ n` and `2`, after identifying `2 ^ (n + 1)` with `2 ^ n * 2 ^ 1`. -/
theorem dyadicConvolution_succ (R : Type) [Field R] (n : ℕ) :
    (Tensor.dyadicConvolution (R := R) (n + 1)) =
      ((Tensor.dyadicConvolution n).kron (Tensor.dyadicConvolution 1)).reindex
        (Fin.cast (pow_succ 2 n)) (Fin.cast (pow_succ 2 n)) (Fin.cast (pow_succ 2 n)) := by
  funext i j o
  simp only [Tensor.dyadicConvolution, Tensor.kron, Tensor.reindex, finProdFinEquiv_symm_apply,
    Fin.coe_divNat, Fin.coe_modNat, Fin.val_cast, pow_one]
  have hi : (i : ℕ) = i % 2 + 2 * (i / 2) := (Nat.mod_add_div _ _).symm
  have hj : (j : ℕ) = j % 2 + 2 * (j / 2) := (Nat.mod_add_div _ _).symm
  have ho : (o : ℕ) = o % 2 + 2 * (o / 2) := (Nat.mod_add_div _ _).symm
  have hx : (i : ℕ) ^^^ j = (i % 2 ^^^ j % 2) + 2 * (i / 2 ^^^ j / 2) := by
    conv_lhs => rw [hi, hj]
    exact xor_add_two_mul _ _ _ _ (Nat.mod_lt _ two_pos) (Nat.mod_lt _ two_pos)
  have hlt : (i : ℕ) % 2 ^^^ (j : ℕ) % 2 < 2 :=
    Nat.xor_lt_two_pow (n := 1) (by simpa using Nat.mod_lt (i : ℕ) two_pos)
      (by simpa using Nat.mod_lt (j : ℕ) two_pos)
  have ho2 := Nat.mod_lt (o : ℕ) two_pos
  rw [hx]
  split_ifs <;> first | (exfalso; omega) | simp

/-- When `2 ≠ 0`, dyadic convolution of length two has rank at most two:
`(x_0 ± x_1)(y_0 ± y_1)` give the sum and the difference of the outputs. -/
noncomputable def dyadicOneDecomposition (R : Type) [Field R] (h2 : (2 : R) ≠ 0) :
    Decomposition (Tensor.dyadicConvolution (R := R) 1) 2 where
  a := ![![1, 1], ![1, -1]]
  b := ![![1, 1], ![1, -1]]
  c := ![![2⁻¹, 2⁻¹], ![2⁻¹, -2⁻¹]]
  coefficients i j o := by
    fin_cases i <;> fin_cases j <;> fin_cases o <;>
      simp [Tensor.dyadicConvolution, Fin.sum_univ_two] <;> field_simp <;> norm_num

/-- When `2 ≠ 0`, dyadic convolution of length `2 ^ n` has rank at most `2 ^ n`. -/
theorem tensorRank_dyadicConvolution_le (R : Type) [Field R] (h2 : (2 : R) ≠ 0) (n : ℕ) :
    tensorRank (Tensor.dyadicConvolution (R := R) n) ≤ 2 ^ n := by
  induction n with
  | zero =>
    refine (tensorRank_le (r := 1) ⟨fun _ _ => 1, fun _ _ => 1, fun _ _ => 1, ?_⟩).trans le_rfl
    intro i j o
    fin_cases i; fin_cases j; fin_cases o
    simp [Tensor.dyadicConvolution]
  | succ n ih =>
    have h := (tensorRank_reindex_le _ (Fin.cast (pow_succ 2 n)) (Fin.cast (pow_succ 2 n))
        (Fin.cast (pow_succ 2 n))).trans
      (tensorRank_kron_le (Tensor.dyadicConvolution (R := R) n) (Tensor.dyadicConvolution 1))
    rw [← dyadicConvolution_succ] at h
    calc tensorRank (Tensor.dyadicConvolution (R := R) (n + 1))
        ≤ tensorRank (Tensor.dyadicConvolution (R := R) n) *
          tensorRank (Tensor.dyadicConvolution (R := R) 1) := h
      _ ≤ 2 ^ n * 2 := Nat.mul_le_mul ih (tensorRank_le (dyadicOneDecomposition R h2))
      _ = 2 ^ (n + 1) := (pow_succ 2 n).symm

/-- In a unital algebra the products `1 · e_a = e_a` make the outputs linearly independent, so
every program needs at least the dimension in products. -/
theorem finrank_le_multiplicativeComplexity_mul (F A : Type*) [Field F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] :
    finrank F A ≤ StraightLine.multiplicativeComplexity (bilinearPolynomials (LinearMap.mul F A)) := by
  classical
  let b := Module.finBasis F A
  rw [multiplicativeComplexity_bilinearPolynomials b b b]
  refine Tensor.le_multiplicativeComplexity_of_linearIndependent _ id ?_
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  have he := congrArg (MvPolynomial.aeval (Fin.append (b.repr 1) (Pi.single a (1 : F)))) hg
  simp only [map_sum, map_smul, Tensor.aeval_bilinearPolynomial, map_zero, id] at he
  have hev : ∀ o, Tensor.eval (fun i j o => algebraMap F F (bilinearTensor b b b (LinearMap.mul F A) i j o))
      (b.repr 1) (Pi.single a 1) o = if o = a then 1 else 0 := by
    intro o
    have h1 : ∑ i, b.repr (b i * b a) o * b.repr 1 i = b.repr (b a) o := by
      conv_rhs => rw [← one_mul (b a), ← b.sum_repr 1, Finset.sum_mul]
      simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, smul_mul_assoc, map_smul,
        Finsupp.smul_apply, smul_eq_mul, mul_comm]
    simp only [Tensor.eval, bilinearTensor, Algebra.algebraMap_self, RingHom.id_apply,
      LinearMap.mul_apply', Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, h1, Basis.repr_self, Finsupp.single_apply]
    by_cases h : o = a
    · simp [h]
    · simp [h, Ne.symm h]
  simp only [hev, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at he
  exact he


theorem main (n : ℕ) (R : Type) [Field R] (hchar2 : (2 : R) ≠ 0) :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.dyadicConvolution n R)) = (2 ^ n) := by
  have hb := quadraticComplexity_bilinearPolynomials_mul (ElementaryAbelian2GroupAlgebras.basis n R)
  rw [ElementaryAbelian2GroupAlgebras.structureTensor_basis] at hb
  apply le_antisymm
  · exact hb.le.trans ((Tensor.quadraticComplexity_le_tensorRank _).trans
      (tensorRank_dyadicConvolution_le R hchar2 n))
  · have hdim := Module.finrank_eq_card_basis (ElementaryAbelian2GroupAlgebras.basis n R)
    have h := finrank_le_multiplicativeComplexity_mul R (ElementaryAbelian2GroupAlgebras n R)
    exact le_trans (by simp [hdim]) (h.trans
      (multiplicativeComplexity_le_quadraticComplexity_bilinearPolynomials _))

end ElementaryAbelianTwoGroupAlgebras.R021929