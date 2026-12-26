import Circuits.Support.Hypercomplex
import Catalogue.Basic
import Mathlib.LinearAlgebra.CrossProduct

/-! Lemmas that the generated proofs of the general rule use to read the catalogue's maps in
coordinates, for algebras that a basis presents without a type of structure constants.

* The coordinates of a product in a basis `b` are a bilinear form in the coordinates of the
  factors, whose coefficients are the structure constants `structureTensor b i j k`, the
  coordinates of the products `b i * b j` (`repr_mul_eq_structureTensor`). Together with
  `Module.Basis.repr_sum_self`, this lemma writes the coordinates of every product of sums
  `∑ i, x i • b i`, nested to any depth, as a polynomial in the coordinates.
* In a monoid algebra with the basis of the monoid's elements, numbered by `e`, the structure
  constant `structureTensor b i j k` is `1` when the elements of indices `i` and `j` multiply to
  the element of index `k`, and `0` otherwise (`structureTensor_monoidAlgebra_reindex`), so that
  `decide` evaluates it from the monoid's multiplication.
* In `R[X]/(g)` with the basis `1, X, …, X^(d-1)`, the structure constant is coordinate `k` of the
  class of `X^(i+j)`, `basisPowCoord b (i + j) k` (`structureTensor_monicQuotientBasis`), which is coefficient `k` of any
  polynomial of degree less than `d` that differs from `X^(i+j)` by a multiple of `g`
  (`monicQuotientBasis_repr_mk_of_dvd`).
* The matrices `Matrix (Fin n) (Fin m) R` with the basis of matrix units numbered row by row:
  `∑ k, x k • E_k` is the matrix with entry `x (m i + j)` at `(i, j)` (`matrix_sum_smul_basis`),
  and coordinate `k` of a matrix is its entry in row `k / m` and column `k % m`
  (`matrix_basis_repr`). -/

namespace Circuits

open OpenTanuki Catalogue Module Finset

variable {R : Type*} [CommRing R]

/-! ### Products in a basis -/

/-- Coordinate `k` of a product `u * v` in a basis `b` is `∑ i j, u_i v_j c_ijk`, where `u_i` and
`v_j` are the coordinates of the factors and `c_ijk := structureTensor b i j k` those of the
product `b i * b j`. -/
theorem repr_mul_eq_structureTensor {A : Type*} [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] {d : ℕ} (b : Basis (Fin d) R A) (u v : A) (k : Fin d) :
    b.repr (u * v) k = ∑ i, ∑ j, b.repr u i * b.repr v j * structureTensor b i j k := by
  conv_lhs => rw [← b.sum_repr u, ← b.sum_repr v]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, map_sum, map_smul,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul, structureTensor_apply]
  exact Finset.sum_comm

/-! ### Monoid algebras -/

/-- In a monoid algebra with the basis of the monoid's elements numbered by `e`, the product of the
basis elements of indices `i` and `j` has coordinate `1` at the index of their product and `0`
elsewhere. -/
theorem structureTensor_monoidAlgebra_reindex {G : Type*} [Monoid G] [DecidableEq G] {d : ℕ}
    (e : G ≃ Fin d) (i j k : Fin d) :
    structureTensor ((MonoidAlgebra.basis G R).reindex e) i j k =
      if e.symm i * e.symm j = e.symm k then 1 else 0 := by
  rw [structureTensor_apply, Basis.reindex_apply, Basis.reindex_apply, Basis.repr_reindex_apply,
    MonoidAlgebra.basis_apply, MonoidAlgebra.basis_apply, MonoidAlgebra.single_mul_single, mul_one]
  simp [MonoidAlgebra.basis, Finsupp.single_apply]

/-! ### Quotients of polynomial rings -/

/-- Coordinate `k` of the class of `X^n` in `R[X]/(g)` in a basis `b`. The generated proofs keep it
folded, so that `simp` evaluates `n` to a numeral before facts about it apply. -/
noncomputable def basisPowCoord {g : Polynomial R} {d : ℕ} (b : Basis (Fin d) R (AdjoinRoot g)) (n : ℕ)
    (k : Fin d) : R :=
  b.repr (AdjoinRoot.mk g (Polynomial.X ^ n)) k

/-- In `R[X]/(g)` with the basis `1, X, …, X^(d-1)` of `monicQuotientBasis`, the product of the
basis elements of indices `i` and `j` is the class of `X^(i+j)`. -/
theorem structureTensor_monicQuotientBasis (g : Polynomial R) (d : ℕ) (hdeg : g.degree ≤ d)
    (hcoeff : g.coeff d = 1) (i j k : Fin d) :
    structureTensor (monicQuotientBasis g d hdeg hcoeff) i j k =
      basisPowCoord (monicQuotientBasis g d hdeg hcoeff) ((i : ℕ) + j) k := by
  rw [structureTensor_apply, monicQuotientBasis_apply, monicQuotientBasis_apply, ← pow_add,
    ← AdjoinRoot.mk_X, ← map_pow, basisPowCoord]

/-- The class of `f` in `R[X]/(g)` has the coordinates `c` when `g` divides
`f - ∑ i, c i X^i`. -/
theorem monicQuotientBasis_repr_mk_of_dvd (g : Polynomial R) (d : ℕ) (hdeg : g.degree ≤ d)
    (hcoeff : g.coeff d = 1) (f : Polynomial R) (c : Fin d → R)
    (h : g ∣ f - ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)) (k : Fin d) :
    (monicQuotientBasis g d hdeg hcoeff).repr (AdjoinRoot.mk g f) k = c k := by
  have hf : AdjoinRoot.mk g f = ∑ i, c i • monicQuotientBasis g d hdeg hcoeff i := by
    rw [AdjoinRoot.mk_eq_mk.mpr h]
    simp only [map_sum, map_mul, AdjoinRoot.mk_C, map_pow, AdjoinRoot.mk_X, monicQuotientBasis_apply,
      Algebra.smul_def, AdjoinRoot.algebraMap_eq]
  rw [hf, Basis.repr_sum_self]

/-! ### Inverses -/

/-- The inverse `inverseRational b` of the generic element of a unital algebra with basis `b` is
the vector `y` of rational functions as soon as the generic element times the element with
coordinates `y` is the identity: `∑ i j, c_ijo X_i y_j = e_o`, where `c_ijo` are the structure
constants and `e` the coordinates of `1`. The matrix of left multiplication by the generic element
is invertible, since at the identity it is the identity matrix. -/
theorem inverseRational_eq_of_mul {F A : Type*} [Field F] [Ring A] [Algebra F A] {d : ℕ}
    (b : Basis (Fin d) F A) (y : Fin d → StraightLine.Division.RatFun d F)
    (hy : ∀ o, ∑ i, ∑ j, algebraMap F _ (structureTensor b i j o) *
      StraightLine.Division.vars d F i * y j = algebraMap F _ (b.repr 1 o)) :
    inverseRational b = y := by
  let P : Matrix (Fin d) (Fin d) (MvPolynomial (Fin d) F) :=
    Matrix.of fun o j => ∑ i, MvPolynomial.C (structureTensor b i j o) * MvPolynomial.X i
  let M : Matrix (Fin d) (Fin d) (StraightLine.Division.RatFun d F) := Matrix.of fun o j =>
    ∑ i, algebraMap F _ (structureTensor b i j o) * StraightLine.Division.vars d F i
  have hMP : M = P.map (algebraMap _ (StraightLine.Division.RatFun d F)) := by
    ext o j
    simp [M, P, StraightLine.Division.vars]
    rfl
  have hdet : M.det ≠ 0 := by
    rw [hMP, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    refine (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin d) F)
      (StraightLine.Division.RatFun d F))).mpr ?_
    intro h0
    have hev : P.map (MvPolynomial.eval (b.repr 1)) = 1 := by
      ext o j
      simp only [Matrix.map_apply, P, Matrix.of_apply, map_sum, map_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_X, Matrix.one_apply]
      have h1 := repr_mul_eq_structureTensor b 1 (b j) o
      simp only [one_mul, Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero, ite_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h1
      rw [show (∑ x, structureTensor b x j o * (b.repr 1) x) = ∑ i, (b.repr 1) i * structureTensor b i j o
        from Finset.sum_congr rfl fun i _ => mul_comm _ _, ← h1]
      exact if_congr eq_comm rfl rfl
    have := congrArg (MvPolynomial.eval (b.repr 1)) h0
    rw [← RingHom.coe_coe (MvPolynomial.eval (b.repr 1)), RingHom.map_det, RingHom.mapMatrix_apply] at this
    simp only [RingHom.coe_coe] at this
    rw [hev, Matrix.det_one, map_zero] at this
    exact one_ne_zero this
  have hmul : M.mulVec y = fun o => algebraMap F _ (b.repr 1 o) := by
    funext o
    simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [← hy o, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
  simp only [Catalogue.inverseRational]
  change M⁻¹.mulVec (fun o => algebraMap F _ (b.repr 1 o)) = y
  rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec]

/-- The coordinates of `1` in a monoid algebra with the basis of the monoid's elements numbered by
`e`: `1` at the index of the identity and `0` elsewhere. -/
theorem monoidAlgebra_reindex_repr_one {G : Type*} [Monoid G] [DecidableEq G] {d : ℕ} (e : G ≃ Fin d)
    (k : Fin d) : ((MonoidAlgebra.basis G R).reindex e).repr 1 k = if e.symm k = 1 then 1 else 0 := by
  rw [Basis.repr_reindex_apply, MonoidAlgebra.one_def, ← MonoidAlgebra.basis_apply, Basis.repr_self,
    Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

/-- The coordinates of `1` in `R[X]/(g)` are those of the class of `X^0`. -/
theorem monicQuotientBasis_repr_one (g : Polynomial R) (d : ℕ) (hdeg : g.degree ≤ d)
    (hcoeff : g.coeff d = 1) (k : Fin d) :
    (monicQuotientBasis g d hdeg hcoeff).repr 1 k = basisPowCoord (monicQuotientBasis g d hdeg hcoeff) 0 k := by
  rw [basisPowCoord, pow_zero, (AdjoinRoot.mk g).map_one]

/-- In a ring with basis `b`, the identity has the coordinates `e` as soon as `∑ i, e_i b_i` is a
left identity for the basis, `∑ i, e_i c_ijk = [j = k]` in the structure constants. -/
theorem repr_one_eq {A : Type*} [Ring A] [Algebra R A] {d : ℕ} (b : Basis (Fin d) R A)
    (e : Fin d → R) (h : ∀ j k, ∑ i, e i * structureTensor b i j k = if j = k then 1 else 0)
    (k : Fin d) : b.repr 1 k = e k := by
  set u := ∑ i, e i • b i
  have hb : ∀ j, u * b j = b j := by
    intro j
    apply b.repr.injective
    ext k
    rw [repr_mul_eq_structureTensor, Basis.repr_self]
    simp only [u, Basis.repr_sum_self, Finsupp.single_apply, mul_ite, mul_one,
      mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [h j k]
  have hu : ∀ x, u * x = x := by
    intro x
    conv_lhs => rw [← b.sum_repr x]
    conv_rhs => rw [← b.sum_repr x]
    simp only [Finset.mul_sum, mul_smul_comm, hb]
  have h1 : u = 1 := by rw [← mul_one u, hu]
  rw [← h1, Basis.repr_sum_self]

/-! ### Matrices -/

/-- Coordinate `k` of a matrix in the basis of matrix units numbered row by row is its entry in
row `k / m` and column `k % m`. -/
theorem matrix_basis_repr {n m : ℕ} (A : Matrix (Fin n) (Fin m) R) (k : Fin (n * m)) :
    ((Matrix.stdBasis R (Fin n) (Fin m)).reindex finProdFinEquiv).repr A k =
      A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  rw [Basis.repr_reindex_apply]
  simp [Matrix.stdBasis, Basis.map_repr, Pi.basis_repr]

/-- In the basis of matrix units numbered row by row, `∑ k, x k • E_k` is the matrix whose entry in
row `i` and column `j` is `x (m i + j)`. -/
theorem matrix_sum_smul_basis {n m : ℕ} (x : Fin (n * m) → R) :
    ∑ k, x k • (Matrix.stdBasis R (Fin n) (Fin m)).reindex finProdFinEquiv k =
      Matrix.of fun i j => x (finProdFinEquiv (i, j)) := by
  apply ((Matrix.stdBasis R (Fin n) (Fin m)).reindex finProdFinEquiv).repr.injective
  ext k
  rw [Basis.repr_sum_self, matrix_basis_repr, Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]

/-- The matrix units numbered by any numbering `e` of the positions: coordinate `k` of a matrix is
its entry at the position `e.symm k`. -/
theorem matrix_basis_repr_reindex {n m N : ℕ} (e : Fin n × Fin m ≃ Fin N) (A : Matrix (Fin n) (Fin m) R)
    (k : Fin N) : ((Matrix.stdBasis R (Fin n) (Fin m)).reindex e).repr A k = A (e.symm k).1 (e.symm k).2 := by
  rw [Basis.repr_reindex_apply]
  simp [Matrix.stdBasis, Basis.map_repr, Pi.basis_repr]

/-- In the basis of matrix units numbered by `e`, `∑ k, x k • E_k` is the matrix whose entry at the
position `(i, j)` is `x (e (i, j))`. -/
theorem matrix_sum_smul_basis_reindex {n m N : ℕ} (e : Fin n × Fin m ≃ Fin N) (x : Fin N → R) :
    ∑ k, x k • (Matrix.stdBasis R (Fin n) (Fin m)).reindex e k = Matrix.of fun i j => x (e (i, j)) := by
  apply ((Matrix.stdBasis R (Fin n) (Fin m)).reindex e).repr.injective
  ext k
  rw [Basis.repr_sum_self, matrix_basis_repr_reindex, Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]

/-- The position `(i, j)` of a matrix with `m` columns has the number `m i + j` row by row. -/
theorem finProdFinEquiv_pair {n m : ℕ} (i : Fin n) (j : Fin m) :
    finProdFinEquiv (i, j) = ⟨(j : ℕ) + m * i, by
      have hi := i.isLt
      have hj := j.isLt
      nlinarith⟩ :=
  Fin.ext (finProdFinEquiv_apply_val _)

/-- In the basis of matrix units numbered row by row, `∑ k, x k • E_k` is the matrix whose entry at
`(i, j)` is `x (m i + j)`, with the index written as a number. -/
theorem matrix_sum_smul_basis_rowMajor {n m : ℕ} (x : Fin (n * m) → R) :
    ∑ k, x k • (Matrix.stdBasis R (Fin n) (Fin m)).reindex finProdFinEquiv k =
      Matrix.of fun (i : Fin n) (j : Fin m) => x ⟨(j : ℕ) + m * i, by
        have hi := i.isLt
        have hj := j.isLt
        nlinarith⟩ := by
  rw [matrix_sum_smul_basis_reindex]
  ext i j
  simp only [Matrix.of_apply, finProdFinEquiv_pair]

/-- Coordinate `k` of a matrix in the basis of matrix units numbered row by row is its entry in
row `k / m` and column `k % m`. -/
theorem matrix_basis_repr_rowMajor {n m : ℕ} (A : Matrix (Fin n) (Fin m) R) (k : Fin (n * m)) :
    ((Matrix.stdBasis R (Fin n) (Fin m)).reindex finProdFinEquiv).repr A k = A k.divNat k.modNat := by
  rw [matrix_basis_repr_reindex, finProdFinEquiv_symm_apply]

/-! ### Linear maps given on a basis -/

/-- A linear map of an algebra given by structure constants, defined on the standard basis by `f`,
sends the element with coordinates `x` to `∑ i, x i • f i`, whose coordinate `k` is
`∑ i, x i * f i k`. -/
theorem structAlg_constr_apply {d : ℕ} {T : Tensor d d d R} (f : Fin d → StructAlg R T) (x : Fin d → R)
    (k : Fin d) :
    ((StructAlg.basis : Basis (Fin d) R (StructAlg R T)).constr R f) (StructAlg.equivFun.symm x) k =
      ∑ i, x i * f i k := by
  rw [Basis.constr_apply_fintype]
  have h := StructAlg.basis_repr (R := R) (T := T)
    (∑ i, (StructAlg.basis : Basis (Fin d) R (StructAlg R T)).equivFun (StructAlg.equivFun.symm x) i • f i) k
  rw [← h, map_sum]
  simp only [map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
    Basis.equivFun_apply, StructAlg.basis_repr]
  rfl

/-! ### Quaternion algebras -/

/-- In the basis `1, i, j, k` of a quaternion algebra `ℍ[R, a, b, c]`, `∑ i, x i • e_i` is the
quaternion with components `x`. -/
theorem quaternionAlgebra_sum_smul_basis {a b c : R} (x : Fin 4 → R) :
    ∑ i, x i • QuaternionAlgebra.basisOneIJK a b c i = (⟨x 0, x 1, x 2, x 3⟩ : QuaternionAlgebra R a b c) := by
  ext <;> simp [Fin.sum_univ_four, QuaternionAlgebra.basisOneIJK]

/-- The coordinates of a quaternion in the basis `1, i, j, k` are its four components. -/
theorem quaternionAlgebra_repr {a b c : R} (q : QuaternionAlgebra R a b c) (k : Fin 4) :
    (QuaternionAlgebra.basisOneIJK a b c).repr q k = ![q.re, q.imI, q.imJ, q.imK] k := by
  rw [QuaternionAlgebra.coe_basisOneIJK_repr]

end Circuits

