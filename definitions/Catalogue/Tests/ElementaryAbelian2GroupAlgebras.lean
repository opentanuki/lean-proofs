import Catalogue.ElementaryAbelian2GroupAlgebras

/-! Checks of the definitions of O000009, M000015, M000016, and M000615 against the records, with
values computed outside Lean from the records' formulas: the lexicographic order of the bit
strings for `n = 3`, the products `e_g e_h = e_{g ⊕ h}` for `n = 3`, the formula
`z_h = ∑ g, x_g y_{g ⊕ h}` and a dyadic convolution for `n = 2`, the Walsh-Hadamard matrices
`((-1)^{g · h})` for `n = 2` and `n = 3` and a transform for `n = 3`, and the squaring polynomials
for `n = 2`. -/

namespace Catalogue.Tests.ElementaryAbelian2GroupAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-- The bit strings of length 3 in lexicographic order. -/
def bitStrings3 : Fin 8 → Fin 3 → ZMod 2 :=
  ![![0, 0, 0], ![0, 0, 1], ![0, 1, 0], ![0, 1, 1], ![1, 0, 0], ![1, 0, 1], ![1, 1, 0], ![1, 1, 1]]

/-! The basis element of index `i` is `e_g` for the `i`-th bit string in lexicographic order. -/

example : ∀ i, (ElementaryAbelian2GroupAlgebras.index 3).symm i = bitStrings3 i := by
  decide

/-- The multiplication table `e_g e_h = e_{g ⊕ h}` of `R[C_2^3]` in the lexicographic order. -/
def table3 : Fin 8 → Fin 8 → Fin 8 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7], ![1, 0, 3, 2, 5, 4, 7, 6], ![2, 3, 0, 1, 6, 7, 4, 5],
    ![3, 2, 1, 0, 7, 6, 5, 4], ![4, 5, 6, 7, 0, 1, 2, 3], ![5, 4, 7, 6, 1, 0, 3, 2],
    ![6, 7, 4, 5, 2, 3, 0, 1], ![7, 6, 5, 4, 3, 2, 1, 0]]

/-- The sums of the listed bit strings follow `table3`. -/
theorem index_table3 : ∀ i j, (ElementaryAbelian2GroupAlgebras.index 3).symm i +
    (ElementaryAbelian2GroupAlgebras.index 3).symm j =
      (ElementaryAbelian2GroupAlgebras.index 3).symm (table3 i j) := by
  decide

example (R : Type*) [CommRing R] (i j : Fin 8) :
    ElementaryAbelian2GroupAlgebras.basis 3 R i * ElementaryAbelian2GroupAlgebras.basis 3 R j =
      ElementaryAbelian2GroupAlgebras.basis 3 R (table3 i j) := by
  simp only [ElementaryAbelian2GroupAlgebras.basis_apply, MonoidAlgebra.single_mul_single,
    one_mul, ← ofAdd_add, index_table3]

/-! Dyadic convolution has the coordinates `z_h = ∑ g, x_g y_{g ⊕ h}`, where `g ⊕ h` is the
product `g * h` of `C_2^n` written multiplicatively. -/

example (n : ℕ) (R : Type*) [CommRing R] (x y : ElementaryAbelian2GroupAlgebras n R)
    (h : Multiplicative (Fin n → ZMod 2)) :
    (dyadicConvolution n R x y).coeff h = ∑ g, x.coeff g * y.coeff (g * h) := by
  have hinv : ∀ g : Multiplicative (Fin n → ZMod 2), g⁻¹ = g := fun g => by
    apply Multiplicative.toAdd.injective
    funext k
    simp only [toAdd_inv, Pi.neg_apply]
    generalize Multiplicative.toAdd g k = a
    revert a
    decide
  simp only [dyadicConvolution, LinearMap.mul_apply', MonoidAlgebra.coeff_mul_eq_sum, hinv]

/-- The dyadic convolution of `(1, 2, 3, 4)` and `(5, 6, 7, 8)` is `(70, 68, 62, 60)`. -/
example : (structureTensor (ElementaryAbelian2GroupAlgebras.basis 2 ℤ)).eval ![1, 2, 3, 4]
    ![5, 6, 7, 8] = ![70, 68, 62, 60] := by
  rw [ElementaryAbelian2GroupAlgebras.structureTensor_basis]
  decide

/-! The Walsh-Hadamard matrices `((-1)^{g · h})_{h, g}` for `n = 2` and `n = 3`, in the
lexicographic order, and the transform of the element with coordinates `1, …, 8`. -/

example : (walshHadamard 2 : Matrix (Fin 4) (Fin 4) ℤ) =
    !![1, 1, 1, 1; 1, -1, 1, -1; 1, 1, -1, -1; 1, -1, -1, 1] := by
  decide

example : (walshHadamard 3 : Matrix (Fin 8) (Fin 8) ℤ) =
    !![1, 1, 1, 1, 1, 1, 1, 1; 1, -1, 1, -1, 1, -1, 1, -1; 1, 1, -1, -1, 1, 1, -1, -1;
      1, -1, -1, 1, 1, -1, -1, 1; 1, 1, 1, 1, -1, -1, -1, -1; 1, -1, 1, -1, -1, 1, -1, 1;
      1, 1, -1, -1, -1, -1, 1, 1; 1, -1, -1, 1, -1, 1, 1, -1] := by
  decide

example : walshHadamardTransform 3 ℤ
    ((ElementaryAbelian2GroupAlgebras.basis 3 ℤ).equivFun.symm ![1, 2, 3, 4, 5, 6, 7, 8]) =
      ![36, -4, -8, 0, -16, 0, 0, 0] := by
  simp only [walshHadamardTransform, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, LinearEquiv.apply_symm_apply, Matrix.mulVecLin_apply]
  decide

/-! Squaring for `n = 2`: `z_h = ∑ g, x_g x_{g ⊕ h}`. -/

example (R : Type*) [CommRing R] : elementaryAbelian2GroupAlgebraSquaring 2 R =
    ![X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2, 2 * (X 0 * X 1 + X 2 * X 3),
      2 * (X 0 * X 2 + X 1 * X 3), 2 * (X 0 * X 3 + X 1 * X 2)] := by
  funext k
  have h := ElementaryAbelian2GroupAlgebras.structureTensor_basis 2 R
  simp only [elementaryAbelian2GroupAlgebraSquaring, diagonalPolynomial]
  change ∑ i, ∑ j, C (structureTensor (ElementaryAbelian2GroupAlgebras.basis 2 R) i j k) *
    X i * X j = _
  rw [h]
  fin_cases k <;> simp [Fin.sum_univ_four, Tensor.dyadicConvolution] <;> ring

end Catalogue.Tests.ElementaryAbelian2GroupAlgebras
