import Catalogue.Biquaternions
import Catalogue.DualQuaternions
import Catalogue.Octonions
import Catalogue.BicomplexNumbers
import Catalogue.Pentarnions
import Catalogue.Support.NaturalMaps
import Circuits.Support

/-! Lemmas that the generated circuit proofs use to read the maps of the hypercomplex algebras in
coordinates.

Each lemma rewrites an element, a product, or a coordinate of one algebra into an explicit
expression in the coordinates over the base ring `R`, so that `simp` turns a coordinate of a map
into a polynomial and `ring` or `linear_combination` compares it with the output of a program.

* Coordinate `o` of a polynomial map `diagonalPolynomial bM bP f`, such as a squaring map, evaluated
  at `x` is coordinate `o` of `f X X` in the basis `bP`, where `X := ∑ i, x i • bM i`
  (`eval_diagonalPolynomial_sum`).
* The quaternions `ℍ[R]` have the basis `1, i, j, k`, so that `∑ i, x i • e_i` is the quaternion
  `⟨x 0, x 1, x 2, x 3⟩` (`quaternion_sum_smul_basis`) and its coordinates are its four components
  (`quaternion_repr`).
* The complex numbers `R[h]/(h^2 + 1)` and the dual numbers `R[ε]/(ε^2)` have the elements
  `complexOf a b := a + bh` and `dualOf a b := a + bε`, whose sums, differences, negatives, and
  products are again of this form, and whose coordinates in the bases `1, h` and `1, ε` are `a` and
  `b`.
* The biquaternions `ℍ[ℂ_R]` and the dual quaternions `ℍ[D_R]` are quaternions over these rings.
  Their basis element of index `t + 4s` is `b_s • c_t`, where `b` is the basis `1, h` or `1, ε` and
  `c` is the basis `1, i, j, k`. So `∑ i, x i • e_i` has the components
  `complexOf (x t) (x (t + 4))` or `dualOf (x t) (x (t + 4))`, and the coordinate of index `t + 4s`
  is coordinate `s` of component `t`.
* The octonions, the bicomplex numbers, and the pentarnions are given by structure constants.
  Their products are written out coordinate by coordinate (`octonion_mul_apply`,
  `bicomplex_mul_apply`, `pentarnion_mul_apply`). -/

namespace Circuits

open OpenTanuki Catalogue Module MvPolynomial Quaternion

variable {R : Type*} [CommRing R]

/-! ### Polynomial maps of bilinear maps -/

/-- The polynomial `diagonalPolynomial bM bP f o` evaluated at `x` is coordinate `o` of `f X X`
for `X := ∑ i, x i • bM i`. -/
theorem eval_diagonalPolynomial_sum {m k : ℕ} {M P : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup P] [Module R P] (bM : Basis (Fin m) R M) (bP : Basis (Fin k) R P)
    (f : M →ₗ[R] M →ₗ[R] P) (x : Fin m → R) (o : Fin k) :
    eval x (diagonalPolynomial bM bP f o) = bP.repr (f (∑ i, x i • bM i) (∑ i, x i • bM i)) o := by
  rw [← eval_diagonalPolynomial, Basis.repr_sum_self]

/-! ### The quaternions -/

/-- In the basis `1, i, j, k`, `∑ i, x i • e_i` is the quaternion with components `x`. -/
theorem quaternion_sum_smul_basis (x : Fin 4 → R) :
    ∑ i, x i • Quaternions.basis R i = (⟨x 0, x 1, x 2, x 3⟩ : ℍ[R]) := by
  ext <;> simp [Fin.sum_univ_four, Quaternions.basis, QuaternionAlgebra.basisOneIJK]

/-- The coordinates of a quaternion in the basis `1, i, j, k` are its four components. -/
theorem quaternion_repr (q : ℍ[R]) (k : Fin 4) :
    (Quaternions.basis R).repr q k = ![q.re, q.imI, q.imJ, q.imK] k := by
  rw [Quaternions.basis, QuaternionAlgebra.coe_basisOneIJK_repr]

/-! ### The complex numbers -/

/-- The complex number `a + bh`, where `h` is the root of `X^2 + 1`. -/
noncomputable def complexOf (a b : R) : ComplexNumbers R :=
  AdjoinRoot.of _ a + AdjoinRoot.root _ * AdjoinRoot.of _ b

/-- The root `h` of `X^2 + 1` satisfies `h^2 = -1`. -/
theorem complex_root_sq : AdjoinRoot.root (Polynomial.X ^ 2 + 1 : Polynomial R) ^ 2 = -1 := by
  have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 + 1 : Polynomial R)
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_one] at h
  linear_combination h

theorem complexOf_add (a b c d : R) :
    complexOf a b + complexOf c d = complexOf (a + c) (b + d) := by
  simp only [complexOf, map_add]; ring

theorem complexOf_sub (a b c d : R) :
    complexOf a b - complexOf c d = complexOf (a - c) (b - d) := by
  simp only [complexOf, map_sub]; ring

theorem complexOf_neg (a b : R) : -complexOf a b = complexOf (-a) (-b) := by
  simp only [complexOf, map_neg]; ring

/-- The product `(a + bh)(c + dh) = (ac - bd) + (ad + bc)h`. -/
theorem complexOf_mul (a b c d : R) :
    complexOf a b * complexOf c d = complexOf (a * c - b * d) (a * d + b * c) := by
  simp only [complexOf, map_sub, map_add, map_mul]
  linear_combination (AdjoinRoot.of _ b * AdjoinRoot.of _ d) * (complex_root_sq (R := R))

theorem complexOf_smul (c a b : R) : c • complexOf a b = complexOf (c * a) (c * b) := by
  simp only [complexOf, Algebra.smul_def, AdjoinRoot.algebraMap_eq, map_mul]; ring

/-- The basis `1, h` of the complex numbers. -/
theorem complex_basis (s : Fin 2) :
    ComplexNumbers.basis R s = complexOf (if s = 0 then 1 else 0) (if s = 1 then 1 else 0) := by
  fin_cases s <;> simp [complexOf, ComplexNumbers.basis, monicQuotientBasis_apply]

/-- The coordinates of `a + bh` in the basis `1, h` are `a` and `b`. -/
theorem complex_repr (a b : R) (s : Fin 2) :
    (ComplexNumbers.basis R).repr (complexOf a b) s = ![a, b] s := by
  have h : complexOf a b = a • ComplexNumbers.basis R 0 + b • ComplexNumbers.basis R 1 := by
    simp only [complex_basis, complexOf_smul, complexOf_add]; simp
  rw [h]
  fin_cases s <;> simp

/-- Complex conjugation sends `a + bh` to `a - bh`. -/
theorem complexConjugation_complexOf (a b : R) :
    complexConjugation R (complexOf a b) = complexOf a (-b) := by
  have h : complexOf a b = a • ComplexNumbers.basis R 0 + b • ComplexNumbers.basis R 1 := by
    simp only [complex_basis, complexOf_smul, complexOf_add]; simp
  rw [h, complexConjugation, map_add, map_smul, map_smul, Basis.constr_basis, Basis.constr_basis]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, complex_basis, complexOf_smul,
    complexOf_neg, complexOf_add]
  simp

/-! ### The dual numbers -/

/-- The dual number `a + bε`, where `ε` is the root of `X^2`. -/
noncomputable def dualOf (a b : R) : DualNumbers R :=
  AdjoinRoot.of _ a + AdjoinRoot.root _ * AdjoinRoot.of _ b

/-- The root `ε` of `X^2` satisfies `ε^2 = 0`. -/
theorem dual_root_sq : AdjoinRoot.root (Polynomial.X ^ 2 : Polynomial R) ^ 2 = 0 := by
  have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 : Polynomial R)
  simpa only [Polynomial.eval₂_X_pow] using h

theorem dualOf_add (a b c d : R) : dualOf a b + dualOf c d = dualOf (a + c) (b + d) := by
  simp only [dualOf, map_add]; ring

theorem dualOf_sub (a b c d : R) : dualOf a b - dualOf c d = dualOf (a - c) (b - d) := by
  simp only [dualOf, map_sub]; ring

theorem dualOf_neg (a b : R) : -dualOf a b = dualOf (-a) (-b) := by
  simp only [dualOf, map_neg]; ring

/-- The product `(a + bε)(c + dε) = ac + (ad + bc)ε`. -/
theorem dualOf_mul (a b c d : R) : dualOf a b * dualOf c d = dualOf (a * c) (a * d + b * c) := by
  simp only [dualOf, map_add, map_mul]
  linear_combination (AdjoinRoot.of _ b * AdjoinRoot.of _ d) * (dual_root_sq (R := R))

theorem dualOf_smul (c a b : R) : c • dualOf a b = dualOf (c * a) (c * b) := by
  simp only [dualOf, Algebra.smul_def, AdjoinRoot.algebraMap_eq, map_mul]; ring

/-- The basis `1, ε` of the dual numbers. -/
theorem dual_basis (s : Fin 2) :
    DualNumbers.basis R s = dualOf (if s = 0 then 1 else 0) (if s = 1 then 1 else 0) := by
  fin_cases s <;> simp [dualOf, DualNumbers.basis, monicQuotientBasis_apply]

/-- The coordinates of `a + bε` in the basis `1, ε` are `a` and `b`. -/
theorem dual_repr (a b : R) (s : Fin 2) :
    (DualNumbers.basis R).repr (dualOf a b) s = ![a, b] s := by
  have h : dualOf a b = a • DualNumbers.basis R 0 + b • DualNumbers.basis R 1 := by
    simp only [dual_basis, dualOf_smul, dualOf_add]; simp
  rw [h]
  fin_cases s <;> simp

/-- The conjugation of the dual numbers sends `a + bε` to `a - bε`. -/
theorem dualNumberConjugation_dualOf (a b : R) :
    dualNumberConjugation R (dualOf a b) = dualOf a (-b) := by
  have h : dualOf a b = a • DualNumbers.basis R 0 + b • DualNumbers.basis R 1 := by
    simp only [dual_basis, dualOf_smul, dualOf_add]; simp
  rw [h, dualNumberConjugation, map_add, map_smul, map_smul, Hypercomplex.diagonalMap_basis,
    Hypercomplex.diagonalMap_basis]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, dual_basis, dualOf_smul, dualOf_add]
  simp

/-! ### The biquaternions and the dual quaternions -/

/-- In the basis `1, i, j, k, h, hi, hj, hk`, `∑ i, x i • e_i` is the biquaternion with components
`x t + x (t + 4) h`. -/
theorem biquaternion_sum_smul_basis (x : Fin 8 → R) :
    ∑ i, x i • Biquaternions.basis R i = (⟨complexOf (x 0) (x 4), complexOf (x 1) (x 5),
      complexOf (x 2) (x 6), complexOf (x 3) (x 7)⟩ : ℍ[ComplexNumbers R]) := by
  rw [Fin.sum_univ_eight, show Biquaternions.basis R 0 = _ from Biquaternions.basis_apply R 0 0,
    show Biquaternions.basis R 1 = _ from Biquaternions.basis_apply R 0 1,
    show Biquaternions.basis R 2 = _ from Biquaternions.basis_apply R 0 2,
    show Biquaternions.basis R 3 = _ from Biquaternions.basis_apply R 0 3,
    show Biquaternions.basis R 4 = _ from Biquaternions.basis_apply R 1 0,
    show Biquaternions.basis R 5 = _ from Biquaternions.basis_apply R 1 1,
    show Biquaternions.basis R 6 = _ from Biquaternions.basis_apply R 1 2,
    show Biquaternions.basis R 7 = _ from Biquaternions.basis_apply R 1 3]
  ext <;> simp [Quaternions.basis, QuaternionAlgebra.basisOneIJK, complex_basis, complexOf_smul,
    complexOf_add]

/-- The coordinate of index `t + 4s` of a biquaternion is coordinate `s` of its component `t`. -/
theorem biquaternion_repr (q : ℍ[ComplexNumbers R]) (k : Fin 8) :
    (Biquaternions.basis R).repr q k = (ComplexNumbers.basis R).repr
      (![q.re, q.imI, q.imJ, q.imK] ((finProdFinEquiv (m := 2) (n := 4)).symm k).2)
      ((finProdFinEquiv (m := 2) (n := 4)).symm k).1 := by
  rw [Biquaternions.basis, Basis.repr_reindex_apply, Basis.smulTower_repr, quaternion_repr]

/-- In the basis `1, i, j, k, ε, εi, εj, εk`, `∑ i, x i • e_i` is the dual quaternion with
components `x t + x (t + 4) ε`. -/
theorem dualQuaternion_sum_smul_basis (x : Fin 8 → R) :
    ∑ i, x i • DualQuaternions.basis R i = (⟨dualOf (x 0) (x 4), dualOf (x 1) (x 5),
      dualOf (x 2) (x 6), dualOf (x 3) (x 7)⟩ : ℍ[DualNumbers R]) := by
  rw [Fin.sum_univ_eight, show DualQuaternions.basis R 0 = _ from DualQuaternions.basis_apply R 0 0,
    show DualQuaternions.basis R 1 = _ from DualQuaternions.basis_apply R 0 1,
    show DualQuaternions.basis R 2 = _ from DualQuaternions.basis_apply R 0 2,
    show DualQuaternions.basis R 3 = _ from DualQuaternions.basis_apply R 0 3,
    show DualQuaternions.basis R 4 = _ from DualQuaternions.basis_apply R 1 0,
    show DualQuaternions.basis R 5 = _ from DualQuaternions.basis_apply R 1 1,
    show DualQuaternions.basis R 6 = _ from DualQuaternions.basis_apply R 1 2,
    show DualQuaternions.basis R 7 = _ from DualQuaternions.basis_apply R 1 3]
  ext <;> simp [Quaternions.basis, QuaternionAlgebra.basisOneIJK, dual_basis, dualOf_smul,
    dualOf_add]

/-- The coordinate of index `t + 4s` of a dual quaternion is coordinate `s` of its component
`t`. -/
theorem dualQuaternion_repr (q : ℍ[DualNumbers R]) (k : Fin 8) :
    (DualQuaternions.basis R).repr q k = (DualNumbers.basis R).repr
      (![q.re, q.imI, q.imJ, q.imK] ((finProdFinEquiv (m := 2) (n := 4)).symm k).2)
      ((finProdFinEquiv (m := 2) (n := 4)).symm k).1 := by
  rw [DualQuaternions.basis, Basis.repr_reindex_apply, Basis.smulTower_repr, quaternion_repr]

/-! ### Algebras given by structure constants -/

/-- The product of two octonions in the basis `e_0, …, e_7`, coordinate by coordinate. -/
theorem octonion_mul_apply (x y : Octonions R) (k : Fin 8) : (x * y) k =
    ![x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3 - x 4 * y 4 - x 5 * y 5 - x 6 * y 6 - x 7 * y 7,
      x 0 * y 1 + x 1 * y 0 + x 2 * y 3 - x 3 * y 2 + x 4 * y 5 - x 5 * y 4 - x 6 * y 7 + x 7 * y 6,
      x 0 * y 2 - x 1 * y 3 + x 2 * y 0 + x 3 * y 1 + x 4 * y 6 + x 5 * y 7 - x 6 * y 4 - x 7 * y 5,
      x 0 * y 3 + x 1 * y 2 - x 2 * y 1 + x 3 * y 0 + x 4 * y 7 - x 5 * y 6 + x 6 * y 5 - x 7 * y 4,
      x 0 * y 4 - x 1 * y 5 - x 2 * y 6 - x 3 * y 7 + x 4 * y 0 + x 5 * y 1 + x 6 * y 2 + x 7 * y 3,
      x 0 * y 5 + x 1 * y 4 - x 2 * y 7 + x 3 * y 6 - x 4 * y 1 + x 5 * y 0 - x 6 * y 3 + x 7 * y 2,
      x 0 * y 6 + x 1 * y 7 + x 2 * y 4 - x 3 * y 5 - x 4 * y 2 + x 5 * y 3 + x 6 * y 0 - x 7 * y 1,
      x 0 * y 7 - x 1 * y 6 + x 2 * y 5 + x 3 * y 4 - x 4 * y 3 - x 5 * y 2 + x 6 * y 1 + x 7 * y 0]
      k := by
  rw [StructAlg.mul_apply]
  change ∑ i : Fin 8, ∑ j : Fin 8, Tensor.cayleyDickson R 3 i j k * x i * y j = _
  simp only [Fin.sum_univ_eight]
  fin_cases k <;> simp [Tensor.cayleyDickson, cdSign] <;> ring

/-- The product of two bicomplex numbers in the basis `1, i₁, i₂, j`, coordinate by
coordinate. -/
theorem bicomplex_mul_apply (x y : BicomplexNumbers R) (k : Fin 4) : (x * y) k =
    ![x 0 * y 0 - x 1 * y 1 - x 2 * y 2 + x 3 * y 3, x 0 * y 1 + x 1 * y 0 - x 2 * y 3 - x 3 * y 2,
      x 0 * y 2 - x 1 * y 3 + x 2 * y 0 - x 3 * y 1, x 0 * y 3 + x 1 * y 2 + x 2 * y 1 + x 3 * y 0]
      k := by
  rw [StructAlg.mul_apply]
  change ∑ i : Fin 4, ∑ j : Fin 4, MulticomplexNumbers.tensor 2 R i j k * x i * y j = _
  simp only [Fin.sum_univ_four, MulticomplexNumbers.tensor, MulticomplexNumbers.sign,
    Finset.card_filter, Fin.sum_univ_two]
  fin_cases k <;> simp (config := { decide := true }) <;> ring

/-- The record's product `Pentarnions.product` of two coordinate vectors, written out. -/
theorem pentarnion_product_apply (x y : Fin 5 → R) (k : Fin 5) : Pentarnions.product R x y k =
    ![x 0 * y 0 - 2 * (x 1 * y 1 + x 2 * y 2 + x 3 * y 3 + x 4 * y 4),
      x 0 * y 1 + y 0 * x 1 +
        ((x 2 * y 3 - x 3 * y 2) - (x 2 * y 4 - x 4 * y 2) - (x 3 * y 4 - x 4 * y 3)),
      x 0 * y 2 + y 0 * x 2 +
        (-(x 1 * y 3 - x 3 * y 1) - (x 1 * y 4 - x 4 * y 1) - (x 3 * y 4 - x 4 * y 3)),
      x 0 * y 3 + y 0 * x 3 +
        ((x 1 * y 2 - x 2 * y 1) - (x 1 * y 4 - x 4 * y 1) - (x 2 * y 4 - x 4 * y 2)),
      x 0 * y 4 + y 0 * x 4 +
        ((x 1 * y 2 - x 2 * y 1) - (x 1 * y 3 - x 3 * y 1) + (x 2 * y 3 - x 3 * y 2))]
      k := by
  fin_cases k <;> simp [Pentarnions.product]

/-- The product of two pentarnions in the basis `1, I, J, K, L`, coordinate by coordinate: the
record's product `(a, u)(b, v) = (ab - 2 u ⬝ v, av + bu + u × v)`. -/
theorem pentarnion_mul_apply (x y : Pentarnions R) (k : Fin 5) : (x * y) k =
    ![x 0 * y 0 - 2 * (x 1 * y 1 + x 2 * y 2 + x 3 * y 3 + x 4 * y 4),
      x 0 * y 1 + y 0 * x 1 +
        ((x 2 * y 3 - x 3 * y 2) - (x 2 * y 4 - x 4 * y 2) - (x 3 * y 4 - x 4 * y 3)),
      x 0 * y 2 + y 0 * x 2 +
        (-(x 1 * y 3 - x 3 * y 1) - (x 1 * y 4 - x 4 * y 1) - (x 3 * y 4 - x 4 * y 3)),
      x 0 * y 3 + y 0 * x 3 +
        ((x 1 * y 2 - x 2 * y 1) - (x 1 * y 4 - x 4 * y 1) - (x 2 * y 4 - x 4 * y 2)),
      x 0 * y 4 + y 0 * x 4 +
        ((x 1 * y 2 - x 2 * y 1) - (x 1 * y 3 - x 3 * y 1) + (x 2 * y 3 - x 3 * y 2))]
      k := by
  rw [Pentarnions.mul_eq_product]
  exact pentarnion_product_apply x y k

end Circuits
