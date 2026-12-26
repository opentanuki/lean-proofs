import Catalogue.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Permanent

/-! Lemmas that the proofs of `code/circuit_coordinate_maps.py` use to read maps on coordinate
spaces and on matrices in coordinates. Each of them lets `decide` read an index through a condition,
whatever form the map's definition gives the index.

* A linear or bilinear map between coordinate spaces `Fin a → R` is determined by its values at the
  standard basis vectors `Pi.single i 1`: coordinate `k` of `f x y` is
  `∑ i, ∑ j, x i * y j * f (Pi.single i 1) (Pi.single j 1) k` (`bilinear_coord`). At a basis vector
  every coordinate that the definition of `f` reads is `1` or `0`, as a condition on indices
  without variables. The variants with casts index the coordinates by numerals equal to the sizes in
  the map's type, such as `2 * 2` or the length of a list of positions.
* The same holds for linear, bilinear, and trilinear maps between modules with bases, such as
  algebras of matrices, read in their bases (`basis_bilinear_coord`, `basis_trilinear_coord`).
* An entry of a vector `![a, ...]` is a condition on its index (`vecCons_apply_ite`), and so is a
  variable of a polynomial evaluated at a point (`eval_X_eq_sum_ite`).
* A coefficient of the characteristic polynomial of a matrix of polynomials, evaluated at a point,
  is that of the evaluated matrix (`eval_charpoly_coeff`).
* The permanent of a square matrix of size `n + 1` is the sum along its first column of the entries
  times the permanents of their minors (`permanent_succ_column_zero`), the expansion that
  `Matrix.det_succ_column_zero` gives for the determinant without its signs. -/

namespace Circuits

open Finset Module

variable {R : Type*} [CommRing R]

/-! ### Coordinate spaces -/

/-- A coordinate vector is the combination of the standard basis vectors with its coordinates. -/
theorem vec_eq_sum_single {a : ℕ} (x : Fin a → R) : x = ∑ i, x i • Pi.single i (1 : R) := by
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- Coordinate `k` of a linear map between coordinate spaces at `x` is `∑ i, x i * f(e_i)_k`. -/
theorem linear_coord {a c : ℕ} (f : (Fin a → R) →ₗ[R] (Fin c → R)) (x : Fin a → R) (k : Fin c) :
    f x k = ∑ i, x i * f (Pi.single i 1) k := by
  calc f x k = f (∑ i, x i • Pi.single i (1 : R)) k := by rw [← vec_eq_sum_single x]
    _ = ∑ i, x i * f (Pi.single i 1) k := by
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Coordinate `k` of a bilinear map between coordinate spaces at `x` and `y` is
`∑ i j, x i * y j * f(e_i, e_j)_k`. -/
theorem bilinear_coord {a b c : ℕ} (f : (Fin a → R) →ₗ[R] (Fin b → R) →ₗ[R] (Fin c → R))
    (x : Fin a → R) (y : Fin b → R) (k : Fin c) :
    f x y k = ∑ i, ∑ j, x i * y j * f (Pi.single i 1) (Pi.single j 1) k := by
  calc f x y k = f (∑ i, x i • Pi.single i (1 : R)) (∑ j, y j • Pi.single j (1 : R)) k := by
        rw [← vec_eq_sum_single x, ← vec_eq_sum_single y]
    _ = ∑ i, ∑ j, x i * y j * f (Pi.single i 1) (Pi.single j 1) k := by
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- `linear_coord` for a map whose coordinate spaces have sizes `a` and `c` that are equal to the
numerals `a'` and `c'`, such as the length of a list of matrix positions, with the inputs and the
outputs indexed by the numerals. -/
theorem linear_coord_cast {a c a' c' : ℕ} (ha : a' = a) (hc : c' = c)
    (f : (Fin a → R) →ₗ[R] (Fin c → R)) (x : Fin a' → R) (k : Fin c') :
    f (fun t => x (Fin.cast ha.symm t)) (Fin.cast hc k) =
      ∑ i, x i * f (Pi.single (Fin.cast ha i) 1) (Fin.cast hc k) := by
  subst ha hc
  simp only [Fin.cast_eq_self]
  exact linear_coord f x k

/-- `bilinear_coord` for a map whose coordinate spaces have sizes `a`, `b`, and `c` that are equal
to the numerals `a'`, `b'`, and `c'`, such as the length of a list of matrix positions, with the
inputs and the outputs indexed by the numerals. -/
theorem bilinear_coord_cast {a b c a' b' c' : ℕ} (ha : a' = a) (hb : b' = b) (hc : c' = c)
    (f : (Fin a → R) →ₗ[R] (Fin b → R) →ₗ[R] (Fin c → R)) (x : Fin a' → R) (y : Fin b' → R)
    (k : Fin c') :
    f (fun t => x (Fin.cast ha.symm t)) (fun t => y (Fin.cast hb.symm t)) (Fin.cast hc k) =
      ∑ i, ∑ j, x i * y j * f (Pi.single (Fin.cast ha i) 1) (Pi.single (Fin.cast hb j) 1)
        (Fin.cast hc k) := by
  subst ha hb hc
  simp only [Fin.cast_eq_self]
  exact bilinear_coord f x y k

/-- An entry of a vector `![a, ...]` at any index, as a condition on the index. The evaluation at
basis vectors uses it for indices that it does not write as numerals: `decide` settles the
condition. -/
theorem vecCons_apply_ite {α : Type*} {n : ℕ} (a : α) (f : Fin n → α) (t : Fin (n + 1)) :
    Matrix.vecCons a f t = if h : t = 0 then a else f (t.pred h) := by
  cases t using Fin.cases <;> simp

/-! ### Modules with bases -/

/-- Coordinate `k` of a linear map at the element with coordinates `x`, read in bases `b` and `b'`,
is `∑ i, x i * b'.repr (f (b i)) k`. -/
theorem basis_linear_coord {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {a c : ℕ} (b : Basis (Fin a) R M) (b' : Basis (Fin c) R N) (f : M →ₗ[R] N) (x : Fin a → R)
    (k : Fin c) : b'.repr (f (∑ i, x i • b i)) k = ∑ i, x i * b'.repr (f (b i)) k := by
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]

/-- Coordinate `k` of a bilinear map at the elements with coordinates `x` and `y`, read in bases,
is `∑ i j, x i * y j * b₃.repr (f (b₁ i) (b₂ j)) k`. -/
theorem basis_bilinear_coord {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂]
    [Module R M₂] [AddCommGroup M₃] [Module R M₃] {a b c : ℕ} (b₁ : Basis (Fin a) R M₁)
    (b₂ : Basis (Fin b) R M₂) (b₃ : Basis (Fin c) R M₃) (f : M₁ →ₗ[R] M₂ →ₗ[R] M₃) (x : Fin a → R)
    (y : Fin b → R) (k : Fin c) :
    b₃.repr (f (∑ i, x i • b₁ i) (∑ j, y j • b₂ j)) k =
      ∑ i, ∑ j, x i * y j * b₃.repr (f (b₁ i) (b₂ j)) k := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.coe_finsetSum,
    Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- `basis_linear_coord` with the coordinates indexed by numerals `a'` and `c'` equal to the sizes of
the bases. -/
theorem basis_linear_coord_cast {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] {a c a' c' : ℕ} (ha : a' = a) (hc : c' = c) (b : Basis (Fin a) R M)
    (b' : Basis (Fin c) R N) (f : M →ₗ[R] N) (x : Fin a' → R) (k : Fin c') :
    b'.repr (f (∑ i, x (Fin.cast ha.symm i) • b i)) (Fin.cast hc k) =
      ∑ i, x i * b'.repr (f (b (Fin.cast ha i))) (Fin.cast hc k) := by
  subst ha hc
  simp only [Fin.cast_eq_self]
  exact basis_linear_coord b b' f x k

/-- `basis_bilinear_coord` with the coordinates indexed by numerals `a'`, `b'`, and `c'` equal to the
sizes of the bases. -/
theorem basis_bilinear_coord_cast {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃] {a b c a' b' c' : ℕ}
    (ha : a' = a) (hb : b' = b) (hc : c' = c) (b₁ : Basis (Fin a) R M₁) (b₂ : Basis (Fin b) R M₂)
    (b₃ : Basis (Fin c) R M₃) (f : M₁ →ₗ[R] M₂ →ₗ[R] M₃) (x : Fin a' → R) (y : Fin b' → R)
    (k : Fin c') :
    b₃.repr (f (∑ i, x (Fin.cast ha.symm i) • b₁ i) (∑ j, y (Fin.cast hb.symm j) • b₂ j))
        (Fin.cast hc k) =
      ∑ i, ∑ j, x i * y j * b₃.repr (f (b₁ (Fin.cast ha i)) (b₂ (Fin.cast hb j))) (Fin.cast hc k) := by
  subst ha hb hc
  simp only [Fin.cast_eq_self]
  exact basis_bilinear_coord b₁ b₂ b₃ f x y k

/-- Coordinate `k` of a trilinear map at the elements with coordinates `x`, `y`, and `z`, read in
bases, is `∑ i j l, x i * y j * z l * b₄.repr (f (b₁ i) (b₂ j) (b₃ l)) k`. -/
theorem basis_trilinear_coord {M₁ M₂ M₃ M₄ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃] [AddCommGroup M₄] [Module R M₄]
    {a b c d : ℕ} (b₁ : Basis (Fin a) R M₁) (b₂ : Basis (Fin b) R M₂) (b₃ : Basis (Fin c) R M₃)
    (b₄ : Basis (Fin d) R M₄) (f : M₁ →ₗ[R] M₂ →ₗ[R] M₃ →ₗ[R] M₄) (x : Fin a → R) (y : Fin b → R)
    (z : Fin c → R) (k : Fin d) :
    b₄.repr (f (∑ i, x i • b₁ i) (∑ j, y j • b₂ j) (∑ l, z l • b₃ l)) k =
      ∑ i, ∑ j, ∑ l, x i * y j * z l * b₄.repr (f (b₁ i) (b₂ j) (b₃ l)) k := by
  rw [basis_linear_coord b₃ b₄ (f (∑ i, x i • b₁ i) (∑ j, y j • b₂ j)) z k]
  have h : ∀ l, b₄.repr (f (∑ i, x i • b₁ i) (∑ j, y j • b₂ j) (b₃ l)) k =
      ∑ i, ∑ j, x i * y j * b₄.repr (f (b₁ i) (b₂ j) (b₃ l)) k := fun l => by
    simpa only [LinearMap.compr₂_apply, LinearMap.applyₗ_apply_apply] using
      basis_bilinear_coord b₁ b₂ b₄ (f.compr₂ (LinearMap.applyₗ (b₃ l))) x y k
  simp only [h, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

/-- `basis_trilinear_coord` with the coordinates indexed by numerals equal to the sizes of the
bases. -/
theorem basis_trilinear_coord_cast {M₁ M₂ M₃ M₄ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃] [AddCommGroup M₄] [Module R M₄]
    {a b c d a' b' c' d' : ℕ} (ha : a' = a) (hb : b' = b) (hc : c' = c) (hd : d' = d)
    (b₁ : Basis (Fin a) R M₁) (b₂ : Basis (Fin b) R M₂) (b₃ : Basis (Fin c) R M₃)
    (b₄ : Basis (Fin d) R M₄) (f : M₁ →ₗ[R] M₂ →ₗ[R] M₃ →ₗ[R] M₄) (x : Fin a' → R) (y : Fin b' → R)
    (z : Fin c' → R) (k : Fin d') :
    b₄.repr (f (∑ i, x (Fin.cast ha.symm i) • b₁ i) (∑ j, y (Fin.cast hb.symm j) • b₂ j)
        (∑ l, z (Fin.cast hc.symm l) • b₃ l)) (Fin.cast hd k) =
      ∑ i, ∑ j, ∑ l, x i * y j * z l *
        b₄.repr (f (b₁ (Fin.cast ha i)) (b₂ (Fin.cast hb j)) (b₃ (Fin.cast hc l))) (Fin.cast hd k) := by
  subst ha hb hc hd
  simp only [Fin.cast_eq_self]
  exact basis_trilinear_coord b₁ b₂ b₃ b₄ f x y z k

/-! ### Polynomials -/

/-- A variable evaluated at `f`, as a sum of conditions on its index. The evaluation of polynomial
maps uses it for every variable, so that `decide` reads the index whatever form the definition gives
it. -/
theorem eval_X_eq_sum_ite {n : ℕ} (f : Fin n → R) (t : Fin n) :
    MvPolynomial.eval f (MvPolynomial.X t) = ∑ i, if t = i then f i else 0 := by
  simp [Finset.sum_ite_eq]

/-- A coefficient of the characteristic polynomial of a matrix of polynomials, evaluated at `f`, is
that coefficient of the characteristic polynomial of the evaluated matrix. -/
theorem eval_charpoly_coeff {σ : Type*} {n : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial σ R))
    (f : σ → R) (k : ℕ) :
    MvPolynomial.eval f (M.charpoly.coeff k) = (M.map (MvPolynomial.eval f)).charpoly.coeff k := by
  rw [Matrix.charpoly_map, Polynomial.coeff_map]

/-! ### Permanents -/

/-- The permanent of a matrix of size `n + 1` is `∑ i, A i 0 * perm(A_i)`, where `A_i` is the minor
without row `i` and column `0`. -/
theorem permanent_succ_column_zero {n : ℕ} (A : Matrix (Fin n.succ) (Fin n.succ) R) :
    A.permanent = ∑ i : Fin n.succ, A i 0 * (A.submatrix i.succAbove Fin.succ).permanent := by
  rw [Matrix.permanent, Finset.univ_perm_fin_succ, ← Finset.univ_product_univ]
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, Finset.sum_product, Matrix.submatrix]
  refine Finset.sum_congr rfl fun i _ => Fin.cases ?_ (fun i => ?_) i
  · simp only [Fin.prod_univ_succ, Matrix.permanent, Finset.mul_sum,
      Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
      Equiv.swap_self, Fin.succAbove_zero, Equiv.coe_refl, id, Matrix.of_apply]
  · rw [← Matrix.permanent_permute_cols (Fin.cycleRange i), Matrix.permanent, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Fin.prod_univ_succ, Fin.succAbove_cycleRange, Equiv.Perm.decomposeFin_symm_apply_zero,
      Equiv.Perm.decomposeFin_symm_apply_succ, Matrix.submatrix_apply, Matrix.of_apply, id]

/-- The permanent of a matrix of size `0` is `1`. -/
theorem permanent_fin_zero (A : Matrix (Fin 0) (Fin 0) R) : A.permanent = 1 :=
  Matrix.permanent_isEmpty

end Circuits
