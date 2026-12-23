import Catalogue.Basic

/-! Definitions shared by the Jordan algebras, the axial and Norton algebras, the Jordan
superalgebras, and the genetic algebras.

* `associatorMap R A` is the associator `(x, y, z) := (xy)z - x(yz)` of an algebra `A`, and
  `jordanTripleMap R A` is the Jordan triple product `{x, y, z} := (xy)z + x(yz) - (xz)y`, both as
  trilinear maps.
* `quadraticRepresentationPolynomial b` gives the coordinates of the quadratic representation
  `U_x y := 2x(xy) - (xx)y` in a basis `b` as polynomials in the coordinates of `x` and then of `y`.
  Evaluating it, and the squaring polynomials `diagonalPolynomial`, at the coordinates of
  elements of an algebra `StructAlg R T` gives the coordinates of `U_x y` and of `x * x`.
* `truncMulCoeff` and `truncDerivMulCoeff` give the products `t^i t^j` and `δ(t^i) t^j` in the
  truncated polynomial algebra `F[t]/(t^p)` with the derivation `δ := d/dt`.
* `upperPairs n` lists the pairs `(i, j)` with `i < j < n` in lexicographic order, and
  `hermitianPosition n a` gives the position and the unit of the basis element with index `a`
  of the Hermitian `n × n` matrices over an algebra with units `u_0 = 1, u_1, …`: first the
  diagonal matrix units, then, for each unit in turn, one element for each pair `i < j` in
  lexicographic order. `hermitianBasisMatrix` and `hermitianCoord` give that basis element as a
  matrix and the coordinate of a matrix with a given index.
* `StructAlg.mul_eq_of_bilin` identifies the product of `StructAlg R T` with a bilinear map whose
  values on basis vectors are the structure constants.
* Equality of elements of `StructAlg R T` is decidable when it is in `R`, and
  `StructAlg.basis_eq_single` writes the standard basis vectors as `Pi.single i 1`, which lets the
  checks compare elements by evaluation. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module

/-! ### Trilinear maps of an algebra -/

/-- The associator `(x, y, z) := (xy)z - x(yz)` of an algebra `A` over `R`, a trilinear map. -/
noncomputable def associatorMap (R : Type*) [CommRing R] (A : Type*) [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] : A →ₗ[R] A →ₗ[R] A →ₗ[R] A :=
  (LinearMap.mul R A).compr₂ (LinearMap.mul R A) -
    (LinearMap.llcomp R A A A).compl₁₂ (LinearMap.mul R A) (LinearMap.mul R A)

/-- The value of the associator is `(xy)z - x(yz)`. -/
@[simp] theorem associatorMap_apply (R : Type*) [CommRing R] (A : Type*) [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] (x y z : A) :
    associatorMap R A x y z = x * y * z - x * (y * z) := by
  simp [associatorMap]

/-- The Jordan triple product `{x, y, z} := (xy)z + x(yz) - (xz)y` of an algebra `A` over `R`, a
trilinear map. -/
noncomputable def jordanTripleMap (R : Type*) [CommRing R] (A : Type*) [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] : A →ₗ[R] A →ₗ[R] A →ₗ[R] A :=
  (LinearMap.mul R A).compr₂ (LinearMap.mul R A) +
    (LinearMap.llcomp R A A A).compl₁₂ (LinearMap.mul R A) (LinearMap.mul R A) -
    (LinearMap.lflip : (A →ₗ[R] A →ₗ[R] A) ≃ₗ[R] _).toLinearMap ∘ₗ
      (LinearMap.mul R A).compr₂ (LinearMap.mul R A)

/-- The value of the Jordan triple product is `(xy)z + x(yz) - (xz)y`. -/
@[simp] theorem jordanTripleMap_apply (R : Type*) [CommRing R] (A : Type*)
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (x y z : A) : jordanTripleMap R A x y z = x * y * z + x * (y * z) - x * z * y := by
  simp [jordanTripleMap]

/-! ### The quadratic representation in coordinates -/

section Quadratic

variable {R : Type*} [CommRing R] {A : Type*} [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] {d : ℕ}

/-- The coordinates `k ↦ ∑ i j, T i j k * u i * v j` of the product of two elements with
coordinate vectors `u` and `v` in an algebra with structure tensor `T`, for coordinates that are
polynomials. -/
noncomputable def tensorPolyMul {σ : Type*} (T : Tensor d d d R) (u v : Fin d → MvPolynomial σ R) :
    Fin d → MvPolynomial σ R :=
  fun k => ∑ i, ∑ j, C (T i j k) * u i * v j

/-- The quadratic representation `U_x y := 2x(xy) - (xx)y` of an algebra with basis `b`: the
coordinates of `U_x y` in `b` as polynomials in the coordinates `X 0, …, X (d - 1)` of `x` and
`X d, …, X (2d - 1)` of `y`. -/
noncomputable def quadraticRepresentationPolynomial (b : Basis (Fin d) R A) :
    Fin d → MvPolynomial (Fin (d + d)) R :=
  let T := structureTensor b
  let x : Fin d → MvPolynomial (Fin (d + d)) R := fun i => X (Fin.castAdd d i)
  let y : Fin d → MvPolynomial (Fin (d + d)) R := fun i => X (Fin.natAdd d i)
  fun k => 2 * tensorPolyMul T x (tensorPolyMul T x y) k - tensorPolyMul T (tensorPolyMul T x x) y k

/-- The coordinates of a product are given by the structure tensor:
`b.repr (u * v) k = ∑ i j, T i j k * b.repr u i * b.repr v j`. -/
theorem repr_mul (b : Basis (Fin d) R A) (u v : A) (k : Fin d) :
    b.repr (u * v) k = ∑ i, ∑ j, structureTensor b i j k * b.repr u i * b.repr v j := by
  conv_lhs => rw [← b.sum_repr u, ← b.sum_repr v]
  simp only [sum_mul, mul_sum, smul_mul_smul_comm, map_sum, map_smul, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, structureTensor_apply]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Evaluating `tensorPolyMul` of the structure tensor at polynomials whose values are the
coordinates of `u` and `v` gives the coordinates of `u * v`. -/
theorem eval_tensorPolyMul {σ : Type*} (b : Basis (Fin d) R A) (p : σ → R)
    (u v : Fin d → MvPolynomial σ R) (u' v' : A) (hu : ∀ i, eval p (u i) = b.repr u' i)
    (hv : ∀ i, eval p (v i) = b.repr v' i) (k : Fin d) :
    eval p (tensorPolyMul (structureTensor b) u v k) = b.repr (u' * v') k := by
  simp only [tensorPolyMul, map_sum, map_mul, eval_C, hu, hv, repr_mul]

/-- Evaluating `quadraticRepresentationPolynomial` at the coordinates of `x` and `y` gives the
coordinates of `U_x y = 2x(xy) - (xx)y`. -/
theorem eval_quadraticRepresentationPolynomial (b : Basis (Fin d) R A) (x y : A) (k : Fin d) :
    eval (Fin.append (b.repr x) (b.repr y)) (quadraticRepresentationPolynomial b k) =
      b.repr ((2 : R) • (x * (x * y)) - x * x * y) k := by
  have hx : ∀ i, eval (Fin.append (b.repr x) (b.repr y)) (X (Fin.castAdd d i)) = b.repr x i :=
    fun i => by rw [eval_X, Fin.append_left]
  have hy : ∀ i, eval (Fin.append (b.repr x) (b.repr y)) (X (Fin.natAdd d i)) = b.repr y i :=
    fun i => by rw [eval_X, Fin.append_right]
  simp only [quadraticRepresentationPolynomial, map_sub, map_mul, map_ofNat, map_smul,
    Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [eval_tensorPolyMul b _ _ _ x (x * y) hx (eval_tensorPolyMul b _ _ _ x y hx hy),
    eval_tensorPolyMul b _ _ _ (x * x) y (eval_tensorPolyMul b _ _ _ x x hx hx) hy]

omit [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] in
/-- The coordinate vector of an element of `StructAlg R T` in its standard basis is the element. -/
theorem StructAlg.coe_basis_repr {T : Tensor d d d R} (x : StructAlg R T) :
    ⇑((StructAlg.basis : Basis (Fin d) R (StructAlg R T)).repr x) = x :=
  funext (StructAlg.basis_repr x)

omit [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] in
/-- Evaluating the squaring polynomials of an algebra given by structure constants at `x` gives
the coordinates of `x * x`. -/
theorem StructAlg.eval_diagonalPolynomial_mul {T : Tensor d d d R} (x : StructAlg R T)
    (k : Fin d) :
    eval x (diagonalPolynomial (StructAlg.basis : Basis (Fin d) R (StructAlg R T))
      StructAlg.basis (LinearMap.mul R (StructAlg R T)) k) = (x * x) k := by
  have h := Catalogue.eval_diagonalPolynomial (StructAlg.basis : Basis (Fin d) R (StructAlg R T))
    StructAlg.basis (LinearMap.mul R (StructAlg R T)) x k
  rwa [StructAlg.coe_basis_repr, StructAlg.basis_repr, LinearMap.mul_apply'] at h

omit [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] in
/-- Evaluating `quadraticRepresentationPolynomial` of an algebra given by structure constants at the
coordinates of `x` followed by those of `y` gives the coordinates of `U_x y = 2x(xy) - (xx)y`. -/
theorem StructAlg.eval_quadraticRepresentationPolynomial {T : Tensor d d d R}
    (x y : StructAlg R T) (k : Fin d) :
    eval (Fin.append x y)
      (quadraticRepresentationPolynomial (StructAlg.basis : Basis (Fin d) R (StructAlg R T)) k) =
      ((2 : R) • (x * (x * y)) - x * x * y) k := by
  have h := Catalogue.eval_quadraticRepresentationPolynomial
    (StructAlg.basis : Basis (Fin d) R (StructAlg R T)) x y k
  rwa [StructAlg.coe_basis_repr, StructAlg.coe_basis_repr, StructAlg.basis_repr] at h

end Quadratic

/-! ### Elements of algebras given by structure constants -/

/-- Equality of elements of `StructAlg R T` is decidable when it is in `R`, coordinate by
coordinate. -/
instance StructAlg.instDecidableEq {R : Type*} [CommRing R] [DecidableEq R] {d : ℕ}
    {T : Tensor d d d R} : DecidableEq (StructAlg R T) :=
  inferInstanceAs (DecidableEq (Fin d → R))

/-- The product of `StructAlg R T` is a bilinear map `f` on coordinate vectors whenever the
structure constants are the values of `f` on standard basis vectors. -/
theorem StructAlg.mul_eq_of_bilin {R : Type*} [CommRing R] {d : ℕ} {T : Tensor d d d R}
    (f : (Fin d → R) →ₗ[R] (Fin d → R) →ₗ[R] (Fin d → R))
    (h : ∀ a b c, T a b c = f (Pi.single a 1) (Pi.single b 1) c) (x y : StructAlg R T) :
    StructAlg.equivFun (x * y) = f (StructAlg.equivFun x) (StructAlg.equivFun y) := by
  have hs : ∀ v : Fin d → R, v = ∑ a, v a • Pi.single a 1 := fun v => by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  funext k
  rw [StructAlg.equivFun_apply, StructAlg.mul_apply]
  conv_rhs => rw [StructAlg.equivFun_apply, StructAlg.equivFun_apply, hs (x : Fin d → R),
    hs (y : Fin d → R)]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, h]
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

/-- The `i`-th standard basis element of `StructAlg R T` is the vector `Pi.single i 1`. -/
theorem StructAlg.basis_eq_single {R : Type*} [CommRing R] {d : ℕ} {T : Tensor d d d R}
    (i : Fin d) : (StructAlg.basis : Basis (Fin d) R (StructAlg R T)) i = Pi.single i 1 :=
  funext fun k => by simp only [StructAlg.basis_apply, Pi.single_apply, eq_comm]

/-! ### Truncated polynomials -/

/-- The coefficient of `t^l` in the product `t^i t^j` of the truncated polynomial algebra
`F[t]/(t^p)`, for `l < p`. -/
def truncMulCoeff (F : Type*) [Field F] (i j l : ℕ) : F :=
  if l = i + j then 1 else 0

/-- The coefficient of `t^l` in `δ(t^i) t^j = i t^(i + j - 1)` in the truncated polynomial algebra
`F[t]/(t^p)` with the derivation `δ := d/dt`, for `l < p`. -/
def truncDerivMulCoeff (F : Type*) [Field F] (i j l : ℕ) : F :=
  if l + 1 = i + j then (i : F) else 0

/-! ### Positions in Hermitian matrices -/

/-- The pairs `(i, j)` with `i < j < n`, in lexicographic order. -/
def upperPairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i => ((List.range n).filter (i < ·)).map fun j => (i, j)

/-- The row `i`, the column `j`, and the unit `t` of the basis element with index `a` of the
Hermitian `n × n` matrices over an algebra with units `u_0 = 1, u_1, …`: the indices `a < n` are
the diagonal matrix units `E_aa` (with `t = 0`), and the following indices run, for each unit
`u_t` in turn, through the pairs `i < j` in lexicographic order, the element of a pair being
`u_t E_ij + ū_t E_ji`. -/
def hermitianPosition (n a : ℕ) : ℕ × ℕ × ℕ :=
  if a < n then (a, a, 0)
  else
    let p := (upperPairs n).getD ((a - n) % (upperPairs n).length) (0, 0)
    (p.1, p.2, (a - n) / (upperPairs n).length)

/-- The basis element with index `a` of the Hermitian `n × n` matrices over an algebra `D` with
units `u t` (where `u 0 = 1`) and conjugation `conj`: the matrix `u_t E_ij + conj(u_t) E_ji` for the
position `(i, j, t) := hermitianPosition n a`, which is the matrix unit `E_ii` when `i = j`. -/
def hermitianBasisMatrix {D : Type*} [Zero D] (n : ℕ) (u : ℕ → D) (conj : D → D) (a : ℕ) :
    Matrix (Fin n) (Fin n) D :=
  fun i j =>
    if (i : ℕ) = (hermitianPosition n a).1 ∧ (j : ℕ) = (hermitianPosition n a).2.1 then
      u (hermitianPosition n a).2.2
    else if (j : ℕ) = (hermitianPosition n a).1 ∧ (i : ℕ) = (hermitianPosition n a).2.1 then
      conj (u (hermitianPosition n a).2.2)
    else 0

/-- The coordinate with index `a` of a Hermitian matrix `M` over an algebra `D`: the component
`comp t` of the entry of `M` at the position `(i, j, t) := hermitianPosition n a`, where `comp t`
is the coefficient of the unit `u t`. -/
def hermitianCoord {D R : Type*} [AddCommMonoid R] (n : ℕ) (comp : ℕ → D → R) (a : ℕ)
    (M : Matrix (Fin n) (Fin n) D) : R :=
  ∑ i : Fin n, ∑ j : Fin n,
    if (i : ℕ) = (hermitianPosition n a).1 ∧ (j : ℕ) = (hermitianPosition n a).2.1 then
      comp (hermitianPosition n a).2.2 (M i j)
    else 0

end Catalogue
