import Circuits.Support.General
import Catalogue.AlternatingGroupAlgebras
import Catalogue.Maps.CyclicConvolutionInverse
import Catalogue.Support.SimpleGroupAlgebras
import OpenTanuki.GroupTheory.GroupAlgebra

/-! Lemmas that the proofs of `code/circuit_group_algebras.py` use to read the maps of monoid
algebras, group algebras, and magma algebras in coordinates.

Let `A` be a free module with a basis `b` numbered by `Fin N`, such as the algebra `R[M]` of a
monoid or a magma `M` with the basis `b i := e_{s i}` for an enumeration `s` of the elements of
`M`. The maps of these algebras send basis elements to basis elements, or to differences of two
of them, through tables `W : Fin N → Fin N → Fin N` of the operation of `M`, such as the index
`W i j` of the product `s i * s j`. Such a table and the matching facts about the elements are
checked by `decide`.

* A linear, bilinear, or trilinear map evaluated at `∑ i, x i • b i` has the coordinates
  `∑ i, x i * c i`, `∑ i, ∑ j, x i * y j * c i j`, and so on, where `c` are the coordinates of its
  values on basis elements (`repr_linear_sum`, `repr_bilinear_sum`, `repr_trilinear_sum`).
* When the map sends `b i` and `b j` to `b (W i j)`, coordinate `k` of its value is the sum of the
  products `x i * y j` with `W i j = k` (`repr_bilinear_table`). When moreover each row `W i` is
  a bijection with inverse `D i`, a left division, this sum is `∑ i, x i * y (D i k)`
  (`repr_bilinear_div`). The commutator, the associator, and the squaring map have the same
  forms (`repr_commutator_div`, `repr_associator_div`, `eval_diagonal_div`), a linear map that
  permutes the basis by `σ` has the coordinates `x (τ k)` for the inverse `τ` of `σ`
  (`repr_linear_perm`), and a matrix applied to the coordinates has the coordinates
  `∑ j, M k j * x j` (`mulVecLin_equivFun_sum`).
* The structure constants of a basis whose elements multiply by a table `W` are `1` at `W i j` and
  `0` elsewhere (`structureTensor_table`), which the proofs for the inverse of the generic element
  use. The inverse in the group algebra of a cyclic group, whose definition inverts the circulant
  matrix, is any vector whose product with the generic element is `e_0`
  (`cyclicConvolutionInverse_eq_of_mul`, `cyclicConvolutionInverse_eq_of_table`).
* A basis indexed by `Fin E` for an expression `E` whose value is `N`, such as
  `Nat.factorial 3 / 2`, is read through its reindexing by `finCongr`, which numbers the same
  basis elements by `Fin N` (`eval_diagonalPolynomial_cast`).
* The basis of the alternating group algebra lists the even permutations in the lexicographic
  order of their one-line notations. Any strictly increasing list of even permutations of the
  right length is this list (`alternating_order_symm`), and the order of two one-line notations
  is decided at the first position where they differ (`toLex_lt_of_witness`). -/

namespace Circuits

open OpenTanuki Catalogue Module MvPolynomial

variable {R : Type*} [CommRing R]

section Coordinates

variable {A : Type*} [AddCommGroup A] [Module R A] {N : ℕ}

/-- Coordinate `k` of a linear map at `∑ i, x i • b i` is `∑ i, x i * c i`, where `c i` is
coordinate `k` of the value at `b i`. -/
theorem repr_linear_sum (b : Basis (Fin N) R A) (f : A →ₗ[R] A) (x : Fin N → R) (k : Fin N) :
    b.repr (f (∑ i, x i • b i)) k = ∑ i, x i * b.repr (f (b i)) k := by
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    smul_eq_mul]

/-- Coordinate `k` of a bilinear map at `∑ i, x i • b i` and `∑ j, y j • b j` is
`∑ i, ∑ j, x i * y j * c i j`, where `c i j` is coordinate `k` of the value at `b i` and `b j`. -/
theorem repr_bilinear_sum (b : Basis (Fin N) R A) (f : A →ₗ[R] A →ₗ[R] A) (x y : Fin N → R)
    (k : Fin N) :
    b.repr (f (∑ i, x i • b i) (∑ j, y j • b j)) k =
      ∑ i, ∑ j, x i * y j * b.repr (f (b i) (b j)) k := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
  simp only [Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Coordinate `k` of a trilinear map at three sums over the basis is
`∑ i, ∑ j, ∑ l, x i * y j * z l * c i j l`, where `c i j l` is coordinate `k` of the value at
`b i`, `b j`, and `b l`. -/
theorem repr_trilinear_sum (b : Basis (Fin N) R A) (f : A →ₗ[R] A →ₗ[R] A →ₗ[R] A)
    (x y z : Fin N → R) (k : Fin N) :
    b.repr (f (∑ i, x i • b i) (∑ j, y j • b j) (∑ l, z l • b l)) k =
      ∑ i, ∑ j, ∑ l, x i * y j * z l * b.repr (f (b i) (b j) (b l)) k := by
  rw [repr_linear_sum b (f (∑ i, x i • b i) (∑ j, y j • b j)) z k]
  have h : ∀ l, b.repr (f (∑ i, x i • b i) (∑ j, y j • b j) (b l)) k =
      ∑ i, ∑ j, x i * y j * b.repr (f (b i) (b j) (b l)) k := fun l => by
    have := repr_bilinear_sum b (f.compr₂ (LinearMap.applyₗ (b l))) x y k
    simpa only [LinearMap.compr₂_apply, LinearMap.applyₗ_apply_apply] using this
  simp only [h, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

/-- Coordinate `k` of the basis element `b t` is `1` for `t = k` and `0` otherwise. -/
theorem repr_basis (b : Basis (Fin N) R A) (t k : Fin N) :
    b.repr (b t) k = if t = k then 1 else 0 := by
  rw [Basis.repr_self, Finsupp.single_apply]

/-- A linear map that sends `b i` to `b (σ i)`, for a permutation `σ` with inverse `τ`, has
coordinate `x (τ k)` at `∑ i, x i • b i`. -/
theorem repr_linear_perm (b : Basis (Fin N) R A) (f : A →ₗ[R] A) (σ τ : Fin N → Fin N)
    (hf : ∀ i, f (b i) = b (σ i)) (h1 : ∀ i, τ (σ i) = i) (h2 : ∀ k, σ (τ k) = k)
    (x : Fin N → R) (k : Fin N) : b.repr (f (∑ i, x i • b i)) k = x (τ k) := by
  rw [repr_linear_sum]
  have h : ∀ i, (σ i = k) ↔ (i = τ k) := fun i => ⟨fun h => h ▸ (h1 i).symm, fun h => h ▸ h2 k⟩
  simp only [hf, repr_basis, h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

/-- For a table `W` whose rows `W i` are bijections with inverses `D i`, the sum of the products
`x i * y j` with `W i j = k` is `∑ i, x i * y (D i k)`. -/
theorem sum_mul_ite_div (W D : Fin N → Fin N → Fin N) (h1 : ∀ i j, D i (W i j) = j)
    (h2 : ∀ i k, W i (D i k) = k) (x y : Fin N → R) (k : Fin N) :
    ∑ i, ∑ j, x i * y j * (if W i j = k then 1 else 0) = ∑ i, x i * y (D i k) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ∀ j, (W i j = k) ↔ (j = D i k) :=
    fun j => ⟨fun h => h ▸ (h1 i j).symm, fun h => h ▸ h2 i k⟩
  simp only [h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The sum of the products `x i * y j` with `W j i = k` is `∑ i, y i * x (D i k)`. -/
theorem sum_mul_ite_div_swap (W D : Fin N → Fin N → Fin N) (h1 : ∀ i j, D i (W i j) = j)
    (h2 : ∀ i k, W i (D i k) = k) (x y : Fin N → R) (k : Fin N) :
    ∑ i, ∑ j, x i * y j * (if W j i = k then 1 else 0) = ∑ i, y i * x (D i k) := by
  rw [Finset.sum_comm, ← sum_mul_ite_div W D h1 h2 y x k]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- A bilinear map that sends `b i` and `b j` to `b (W i j)` has coordinate `k` equal to the
sum of the products `x i * y j` with `W i j = k`. -/
theorem repr_bilinear_table (b : Basis (Fin N) R A) (f : A →ₗ[R] A →ₗ[R] A)
    (W : Fin N → Fin N → Fin N) (hf : ∀ i j, f (b i) (b j) = b (W i j)) (x y : Fin N → R)
    (k : Fin N) :
    b.repr (f (∑ i, x i • b i) (∑ j, y j • b j)) k =
      ∑ i, ∑ j, if W i j = k then x i * y j else 0 := by
  rw [repr_bilinear_sum]
  simp only [hf, repr_basis, mul_ite, mul_one, mul_zero]

/-- A bilinear map that sends `b i` and `b j` to `b (W i j)`, where each row `W i` has the
inverse `D i`, has coordinate `k` equal to `∑ i, x i * y (D i k)`. -/
theorem repr_bilinear_div (b : Basis (Fin N) R A) (f : A →ₗ[R] A →ₗ[R] A)
    (W D : Fin N → Fin N → Fin N) (hf : ∀ i j, f (b i) (b j) = b (W i j))
    (h1 : ∀ i j, D i (W i j) = j) (h2 : ∀ i k, W i (D i k) = k) (x y : Fin N → R) (k : Fin N) :
    b.repr (f (∑ i, x i • b i) (∑ j, y j • b j)) k = ∑ i, x i * y (D i k) := by
  rw [repr_bilinear_sum, ← sum_mul_ite_div W D h1 h2 x y k]
  simp only [hf, repr_basis]

/-- A bilinear map that sends `b i` and `b j` to `b (W i j) - b (W j i)`, such as the commutator
of a product, has coordinate `k` equal to `∑ i, x i * y (D i k) - ∑ i, y i * x (D i k)` when each
row `W i` has the inverse `D i`. -/
theorem repr_commutator_div (b : Basis (Fin N) R A) (f : A →ₗ[R] A →ₗ[R] A)
    (W D : Fin N → Fin N → Fin N) (hf : ∀ i j, f (b i) (b j) = b (W i j) - b (W j i))
    (h1 : ∀ i j, D i (W i j) = j) (h2 : ∀ i k, W i (D i k) = k) (x y : Fin N → R) (k : Fin N) :
    b.repr (f (∑ i, x i • b i) (∑ j, y j • b j)) k =
      ∑ i, x i * y (D i k) - ∑ i, y i * x (D i k) := by
  rw [repr_bilinear_sum, ← sum_mul_ite_div W D h1 h2 x y k,
    ← sum_mul_ite_div_swap W D h1 h2 x y k, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hf, map_sub, Finsupp.sub_apply, repr_basis, repr_basis]
  ring

/-- A bilinear map that sends `b i` and `b j` to `b (W i j) - b (W j i)` has coordinate `k`
equal to the sum of `x i * y j` with `W i j = k` minus the sum with `W j i = k`. -/
theorem repr_commutator_table (b : Basis (Fin N) R A) (f : A →ₗ[R] A →ₗ[R] A)
    (W : Fin N → Fin N → Fin N) (hf : ∀ i j, f (b i) (b j) = b (W i j) - b (W j i))
    (x y : Fin N → R) (k : Fin N) :
    b.repr (f (∑ i, x i • b i) (∑ j, y j • b j)) k =
      ∑ i, ∑ j, ((if W i j = k then x i * y j else 0) - if W j i = k then x i * y j else 0) := by
  rw [repr_bilinear_sum]
  simp only [hf, map_sub, Finsupp.sub_apply, repr_basis, mul_sub, mul_ite, mul_one, mul_zero]

/-- A trilinear map that sends `b i`, `b j`, and `b l` to `b (W (W i j) l) - b (W i (W j l))`,
such as the associator of a product, has coordinate `k` equal to
`∑ i, ∑ j, x i * y j * z (D (W i j) k) - ∑ i, ∑ j, x i * y j * z (D j (D i k))` when each row
`W i` has the inverse `D i`. -/
theorem repr_associator_div (b : Basis (Fin N) R A) (f : A →ₗ[R] A →ₗ[R] A →ₗ[R] A)
    (W D : Fin N → Fin N → Fin N)
    (hf : ∀ i j l, f (b i) (b j) (b l) = b (W (W i j) l) - b (W i (W j l)))
    (h1 : ∀ i j, D i (W i j) = j) (h2 : ∀ i k, W i (D i k) = k) (x y z : Fin N → R) (k : Fin N) :
    b.repr (f (∑ i, x i • b i) (∑ j, y j • b j) (∑ l, z l • b l)) k =
      ∑ i, ∑ j, x i * y j * z (D (W i j) k) - ∑ i, ∑ j, x i * y j * z (D j (D i k)) := by
  rw [repr_trilinear_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e1 : ∀ l, (W (W i j) l = k) ↔ (l = D (W i j) k) :=
    fun l => ⟨fun h => h ▸ (h1 _ l).symm, fun h => h ▸ h2 _ k⟩
  have e2 : ∀ l, (W i (W j l) = k) ↔ (l = D j (D i k)) := fun l =>
    ⟨fun h => by rw [← h, h1, h1], fun h => by rw [h, h2, h2]⟩
  simp only [hf, map_sub, Finsupp.sub_apply, repr_basis, e1, e2, mul_sub, mul_ite, mul_one,
    mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- A trilinear map that sends `b i`, `b j`, and `b l` to `b (W (W i j) l) - b (W i (W j l))` has
coordinate `k` equal to the sum of `x i * y j * z l` with `W (W i j) l = k` minus the sum with
`W i (W j l) = k`. -/
theorem repr_associator_table (b : Basis (Fin N) R A) (f : A →ₗ[R] A →ₗ[R] A →ₗ[R] A)
    (W : Fin N → Fin N → Fin N)
    (hf : ∀ i j l, f (b i) (b j) (b l) = b (W (W i j) l) - b (W i (W j l)))
    (x y z : Fin N → R) (k : Fin N) :
    b.repr (f (∑ i, x i • b i) (∑ j, y j • b j) (∑ l, z l • b l)) k =
      ∑ i, ∑ j, ∑ l, ((if W (W i j) l = k then x i * y j * z l else 0) -
        if W i (W j l) = k then x i * y j * z l else 0) := by
  rw [repr_trilinear_sum]
  simp only [hf, map_sub, Finsupp.sub_apply, repr_basis, mul_sub, mul_ite, mul_one, mul_zero]

/-- The squaring polynomials of a bilinear map that sends `b i` and `b j` to `b (W i j)`, where
each row `W i` has the inverse `D i`, evaluate at `x` to `∑ i, x i * x (D i k)`. -/
theorem eval_diagonal_div (b : Basis (Fin N) R A) (f : A →ₗ[R] A →ₗ[R] A)
    (W D : Fin N → Fin N → Fin N) (hf : ∀ i j, f (b i) (b j) = b (W i j))
    (h1 : ∀ i j, D i (W i j) = j) (h2 : ∀ i k, W i (D i k) = k) (x : Fin N → R) (k : Fin N) :
    eval x (diagonalPolynomial b b f k) = ∑ i, x i * x (D i k) := by
  rw [eval_diagonalPolynomial_sum, repr_bilinear_div b f W D hf h1 h2]

/-- The squaring polynomials of a bilinear map that sends `b i` and `b j` to `b (W i j)` evaluate
at `x` to the sum of the products `x i * x j` with `W i j = k`. -/
theorem eval_diagonal_table (b : Basis (Fin N) R A) (f : A →ₗ[R] A →ₗ[R] A)
    (W : Fin N → Fin N → Fin N) (hf : ∀ i j, f (b i) (b j) = b (W i j)) (x : Fin N → R)
    (k : Fin N) :
    eval x (diagonalPolynomial b b f k) = ∑ i, ∑ j, if W i j = k then x i * x j else 0 := by
  rw [eval_diagonalPolynomial_sum, repr_bilinear_table b f W hf]

/-- A linear map `M.mulVecLin ∘ₗ b.equivFun`, which applies the matrix `M` to the coordinates in
the basis `b`, has coordinate `k` equal to `∑ j, M k j * x j` at `∑ i, x i • b i`. -/
theorem mulVecLin_equivFun_sum {d : ℕ} (b : Basis (Fin N) R A) (M : Matrix (Fin d) (Fin N) R)
    (x : Fin N → R) (k : Fin d) :
    (M.mulVecLin ∘ₗ b.equivFun.toLinearMap) (∑ i, x i • b i) k = ∑ j, M k j * x j := by
  rw [← Basis.equivFun_symm_apply]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]

end Coordinates

section Structure

variable {A : Type*} [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A]
  [IsScalarTower R A A] {N : ℕ}

/-- When the basis elements multiply by the table `W`, the structure constant
`structureTensor b i j k` is `1` for `W i j = k` and `0` otherwise. -/
theorem structureTensor_table (b : Basis (Fin N) R A) (W : Fin N → Fin N → Fin N)
    (hW : ∀ i j, b i * b j = b (W i j)) (i j k : Fin N) :
    structureTensor b i j k = if W i j = k then 1 else 0 := by
  rw [structureTensor_apply, hW, repr_basis]

end Structure

/-- The inverse `cyclicConvolutionInverse n F` of the generic element of `F[C_n]` is the vector `y`
of rational functions as soon as the generic element times the element with coordinates `y` is
`e_0`: `∑ j, x_{k - j} y_j = [k = 0]`. The circulant matrix of the generic element is
invertible, since at `e_0` it is the identity matrix. -/
theorem cyclicConvolutionInverse_eq_of_mul {n : ℕ} [NeZero n] {F : Type*} [Field F]
    (y : Fin n → StraightLine.Division.RatFun n F)
    (hy : ∀ k, ∑ j, StraightLine.Division.vars n F (k - j) * y j =
      (Pi.single 0 1 : Fin n → StraightLine.Division.RatFun n F) k) :
    cyclicConvolutionInverse n F = y := by
  let P : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) F) :=
    Matrix.of fun k j => MvPolynomial.X (k - j)
  let C : Matrix (Fin n) (Fin n) (StraightLine.Division.RatFun n F) :=
    Matrix.of fun k j => StraightLine.Division.vars n F (k - j)
  have hCP : C = P.map (algebraMap _ (StraightLine.Division.RatFun n F)) := by
    ext k j
    rfl
  have hdet : C.det ≠ 0 := by
    rw [hCP, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    refine (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin n) F)
      (StraightLine.Division.RatFun n F))).mpr ?_
    intro h0
    have hev : P.map (MvPolynomial.eval (Pi.single (0 : Fin n) (1 : F))) = 1 := by
      ext k j
      simp only [Matrix.map_apply, P, Matrix.of_apply, MvPolynomial.eval_X, Matrix.one_apply,
        Pi.single_apply, sub_eq_zero]
    have := congrArg (MvPolynomial.eval (Pi.single (0 : Fin n) (1 : F))) h0
    rw [← RingHom.coe_coe (MvPolynomial.eval _), RingHom.map_det, RingHom.mapMatrix_apply] at this
    simp only [RingHom.coe_coe] at this
    rw [hev, Matrix.det_one, map_zero] at this
    exact one_ne_zero this
  have hmul : C.mulVec y = Pi.single 0 1 := by
    funext k
    simp only [C, Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact hy k
  show C⁻¹.mulVec (Pi.single 0 1) = y
  rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec]

/-- The inverse `cyclicConvolutionInverse n F` is the vector `y` as soon as
`∑ j, x_{S k j} y_j = [k = 0]` for a table `S` of the differences `k - j`. -/
theorem cyclicConvolutionInverse_eq_of_table {n : ℕ} [NeZero n] {F : Type*} [Field F]
    (S : Fin n → Fin n → Fin n) (hS : ∀ k j, k - j = S k j)
    (y : Fin n → StraightLine.Division.RatFun n F)
    (hy : ∀ k, ∑ j, StraightLine.Division.vars n F (S k j) * y j =
      (Pi.single 0 1 : Fin n → StraightLine.Division.RatFun n F) k) :
    cyclicConvolutionInverse n F = y :=
  cyclicConvolutionInverse_eq_of_mul y fun k => by simpa only [hS] using hy k

section Cast

variable {A : Type*} [AddCommGroup A] [Module R A]

/-- For a basis `b` indexed by `Fin E` and `E = N`, the squaring polynomials of `f` evaluated at
`x : Fin N → R` through the cast of the indices are those of the basis `b.reindex (finCongr h)`,
which lists the same elements indexed by `Fin N`. -/
theorem eval_diagonalPolynomial_cast {E N : ℕ} (b : Basis (Fin E) R A) (f : A →ₗ[R] A →ₗ[R] A)
    (h : E = N) (x : Fin N → R) (k : Fin N) :
    eval (fun i => x (Fin.cast h i)) (diagonalPolynomial b b f (Fin.cast h.symm k)) =
      eval x (diagonalPolynomial (b.reindex (finCongr h)) (b.reindex (finCongr h)) f k) := by
  subst h
  simp only [Fin.cast_eq_self, finCongr_refl, Basis.reindex_refl]

end Cast

/-! ### The alternating groups -/

/-- A list of `N` even permutations of `n` letters, `n ≥ 2` and `n!/2 = N`, whose one-line
notations increase in lexicographic order is the numbering of the basis of `R[A_n]`. -/
theorem alternating_order_symm (n N : ℕ) (hn : 2 ≤ n) (h : n.factorial / 2 = N)
    (g : Fin N → AlternatingGroups n)
    (hmono : StrictMono fun i => toLex ⇑(g i : Equiv.Perm (Fin n))) (i : Fin N) :
    (AlternatingGroupAlgebras.order n hn).symm (Fin.cast h.symm i) = g i := by
  subst h
  rw [Fin.cast_eq_self, Equiv.symm_apply_eq]
  show i = ((AlternatingGroupAlgebras.oneLineNotations n).orderIsoOfFin
    (AlternatingGroupAlgebras.card_oneLineNotations n hn)).symm
      ⟨toLex ⇑(g i : Equiv.Perm (Fin n)), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  rw [eq_comm, OrderIso.symm_apply_eq]
  apply Subtype.ext
  rw [Finset.coe_orderIsoOfFin_apply]
  exact congrFun (Finset.orderEmbOfFin_unique (AlternatingGroupAlgebras.card_oneLineNotations n hn)
    (f := fun i => toLex ⇑(g i : Equiv.Perm (Fin n)))
    (fun x => Finset.mem_image_of_mem _ (Finset.mem_univ _)) hmono) i

/-- One-line notations compare in lexicographic order at the first position where they
differ. -/
theorem toLex_lt_of_witness {n : ℕ} {a b : Fin n → Fin n} (i : Fin n) (h1 : ∀ j < i, a j = b j)
    (h2 : a i < b i) : toLex a < toLex b := ⟨i, h1, h2⟩

end Circuits
