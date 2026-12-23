import OpenTanuki.Algebra.Structure
import OpenTanuki.Complexity.Division
import OpenTanuki.Standard.MatrixMultiplication
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! The shared layer of the catalogue definitions.

* `StructAlg R T` is the algebra on `Fin d → R` whose product is given by a structure tensor
  `T : Tensor d d d R`, so that `(x * y) k = ∑ i j, T i j k * x i * y j`. Its standard basis
  `StructAlg.basis` has structure tensor `T`. A two-sided identity and associativity make it a
  ring (`StructAlg.ring`), and alternation and the Jacobi identity make it a Lie ring with the
  product as bracket (`StructAlg.lieRing`, `StructAlg.lieAlgebra`).
* `tensorBilin T` is the bilinear map `(x, y) ↦ T.eval x y` between coordinate spaces.
* `diagonalPolynomial bM bP f` gives the coordinates of `x ↦ f x x` for a bilinear map `f` as
  polynomials in the coordinates of `x`, such as the squaring map of an algebra.
* `inverseRational b` gives the coordinates of the inverse of the generic element of a unital
  algebra with basis `b` as rational functions of its coordinates.
* `monicQuotientBasis g d` is the basis `1, x, …, x^(d - 1)` of `R[x] / (g)` for a monic
  polynomial `g` of degree `d`, over every commutative ring.
* `IsPrincipalRoot ω n` says that `ω` is a principal `n`-th root of unity. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module

/-! ### Algebras given by structure constants -/

/-- The algebra on `Fin d → R` whose product is given by the structure tensor `T`, so that
`(x * y) k = ∑ i j, T i j k * x i * y j`. -/
def StructAlg (R : Type*) {d : ℕ} (_T : Tensor d d d R) : Type _ := Fin d → R

namespace StructAlg

variable {R : Type*} [CommRing R] {d : ℕ} {T : Tensor d d d R}

/-- The addition of `StructAlg R T` is that of `Fin d → R`. -/
instance : AddCommGroup (StructAlg R T) := inferInstanceAs (AddCommGroup (Fin d → R))

/-- The scalar multiplication of `StructAlg R T` is that of `Fin d → R`. -/
instance : Module R (StructAlg R T) := inferInstanceAs (Module R (Fin d → R))

/-- The product of `StructAlg R T`, `(x * y) k = ∑ i j, T i j k * x i * y j`. -/
instance : Mul (StructAlg R T) := ⟨fun x y => T.eval x y⟩

/-- The coordinates of `0` are `0`. -/
@[simp] theorem zero_apply (k : Fin d) : (0 : StructAlg R T) k = 0 := rfl

/-- Coordinates of a sum. -/
@[simp] theorem add_apply (x y : StructAlg R T) (k : Fin d) : (x + y) k = x k + y k := rfl

/-- Coordinates of a negation. -/
@[simp] theorem neg_apply (x : StructAlg R T) (k : Fin d) : (-x) k = -x k := rfl

/-- Coordinates of a difference. -/
@[simp] theorem sub_apply (x y : StructAlg R T) (k : Fin d) : (x - y) k = x k - y k := rfl

/-- Coordinates of a scalar multiple. -/
@[simp] theorem smul_apply (r : R) (x : StructAlg R T) (k : Fin d) : (r • x) k = r * x k := rfl

/-- Coordinates of a product: `(x * y) k = ∑ i j, T i j k * x i * y j`. -/
theorem mul_apply (x y : StructAlg R T) (k : Fin d) :
    (x * y) k = ∑ i, ∑ j, T i j k * x i * y j := rfl

omit [CommRing R] in
/-- Elements with equal coordinates are equal. -/
theorem ext {x y : StructAlg R T} (h : ∀ k, x k = y k) : x = y := funext h

private theorem mul_add' (x y z : StructAlg R T) : x * (y + z) = x * y + x * z :=
  ext fun k => by simp only [mul_apply, add_apply, mul_add, sum_add_distrib]

private theorem add_mul' (x y z : StructAlg R T) : (x + y) * z = x * z + y * z :=
  ext fun k => by simp only [mul_apply, add_apply, mul_add, add_mul, sum_add_distrib]

private theorem zero_mul' (x : StructAlg R T) : 0 * x = 0 :=
  ext fun k => by simp only [mul_apply, zero_apply, mul_zero, zero_mul, sum_const_zero]

private theorem mul_zero' (x : StructAlg R T) : x * 0 = 0 :=
  ext fun k => by simp only [mul_apply, zero_apply, mul_zero, sum_const_zero]

/-- The product given by a structure tensor is distributive, which makes `StructAlg R T` a
nonunital, nonassociative ring. -/
instance : NonUnitalNonAssocRing (StructAlg R T) :=
  { (inferInstance : AddCommGroup (StructAlg R T)) with
    mul := (· * ·)
    left_distrib := mul_add'
    right_distrib := add_mul'
    zero_mul := zero_mul'
    mul_zero := mul_zero' }

/-- Scalars move out of the left factor of a product. -/
instance : IsScalarTower R (StructAlg R T) (StructAlg R T) :=
  ⟨fun r x y => ext fun k => by
    simp only [smul_eq_mul, mul_apply, smul_apply, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring⟩

/-- Scalars move out of the right factor of a product. -/
instance : SMulCommClass R (StructAlg R T) (StructAlg R T) :=
  ⟨fun r x y => ext fun k => by
    simp only [smul_eq_mul, mul_apply, smul_apply, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring⟩

/-- The coordinates of an element, a linear equivalence with `Fin d → R`. -/
def equivFun : StructAlg R T ≃ₗ[R] (Fin d → R) := LinearEquiv.refl R (Fin d → R)

/-- The coordinate vector of `x` is `x` itself. -/
@[simp] theorem equivFun_apply (x : StructAlg R T) : equivFun x = x := rfl

/-- The element with coordinate vector `x` is `x` itself. -/
@[simp] theorem equivFun_symm_apply (x : Fin d → R) : (equivFun.symm x : StructAlg R T) = x := rfl

/-- The standard basis of `StructAlg R T`, whose `i`-th element has coordinate `1` at `i` and
`0` elsewhere. -/
noncomputable def basis : Basis (Fin d) R (StructAlg R T) := Basis.ofEquivFun equivFun

/-- The coordinates in the standard basis are the entries. -/
@[simp] theorem basis_repr (x : StructAlg R T) (k : Fin d) : basis.repr x k = x k := rfl

/-- The `i`-th standard basis element has coordinate `1` at `i` and `0` elsewhere. -/
theorem basis_apply (i k : Fin d) : (basis : Basis (Fin d) R (StructAlg R T)) i k =
    if i = k then 1 else 0 := by
  simp only [basis, Basis.coe_ofEquivFun]
  exact Pi.single_apply i 1 k |>.trans (by simp only [eq_comm])

/-- `StructAlg R T` is a free module, with the standard basis. -/
instance : Module.Free R (StructAlg R T) := Module.Free.of_basis basis

/-- `StructAlg R T` is a finitely generated module, with the standard basis. -/
instance : Module.Finite R (StructAlg R T) := Module.Finite.of_basis basis

/-- The coordinates of the product of two basis elements are the structure constants. -/
theorem basis_mul_basis_apply (i j k : Fin d) :
    (basis i * basis j : StructAlg R T) k = T i j k := by
  rw [mul_apply, Finset.sum_eq_single i (fun a _ ha => by simp [basis_apply, Ne.symm ha])
    (by simp), Finset.sum_eq_single j (fun b _ hb => by simp [basis_apply, Ne.symm hb]) (by simp)]
  simp [basis_apply]

/-- The structure tensor of `StructAlg R T` in its standard basis is `T`. -/
theorem structureTensor_basis : structureTensor (basis : Basis (Fin d) R (StructAlg R T)) = T := by
  funext i j k
  rw [structureTensor_apply, basis_repr, basis_mul_basis_apply]

/-- The basis element `i₀` is a left identity when its row of structure constants is the
identity matrix. -/
theorem basis_mul_of_tensor {i₀ : Fin d} (h : ∀ j k, T i₀ j k = if j = k then 1 else 0)
    (x : StructAlg R T) : basis i₀ * x = x :=
  ext fun k => by
    rw [mul_apply, Finset.sum_eq_single i₀ (fun a _ ha => by simp [basis_apply, Ne.symm ha])
      (by simp)]
    simp only [basis_apply, h, ite_mul, one_mul, zero_mul]
    exact Fintype.sum_ite_eq' k fun j => x j

/-- The basis element `j₀` is a right identity when its column of structure constants is the
identity matrix. -/
theorem mul_basis_of_tensor {j₀ : Fin d} (h : ∀ i k, T i j₀ k = if i = k then 1 else 0)
    (x : StructAlg R T) : x * basis j₀ = x :=
  ext fun k => by
    rw [mul_apply, Finset.sum_comm, Finset.sum_eq_single j₀
      (fun b _ hb => by simp [basis_apply, Ne.symm hb]) (by simp)]
    simp only [basis_apply, h, ite_mul, one_mul, zero_mul, mul_one, ↓reduceIte]
    exact Fintype.sum_ite_eq' k fun j => x j

/-- The product is associative when the structure constants satisfy the associativity
equations `∑ m, T i j m * T m k l = ∑ m, T j k m * T i m l`. -/
theorem mul_assoc_of_tensor (h : ∀ i j k l, ∑ m, T i j m * T m k l = ∑ m, T j k m * T i m l)
    (x y z : StructAlg R T) : x * y * z = x * (y * z) := by
  refine ext fun l => ?_
  simp only [mul_apply, sum_mul, mul_sum]
  have lhs : ∀ f : Fin d → Fin d → Fin d → Fin d → R,
      ∑ a, ∑ c, ∑ i, ∑ j, f a c i j = ∑ i, ∑ j, ∑ c, ∑ a, f a c i j := fun f =>
    (sum_congr rfl fun a _ => sum_comm.trans (sum_congr rfl fun i _ => sum_comm)).trans
      (sum_comm.trans (sum_congr rfl fun i _ => sum_comm.trans (sum_congr rfl fun j _ => sum_comm)))
  have rhs : ∀ f : Fin d → Fin d → Fin d → Fin d → R,
      ∑ i, ∑ b, ∑ j, ∑ c, f i b j c = ∑ i, ∑ j, ∑ c, ∑ b, f i b j c := fun f =>
    sum_congr rfl fun i _ => sum_comm.trans (sum_congr rfl fun j _ => sum_comm)
  refine (lhs _).trans (Eq.trans ?_ (rhs _).symm)
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun c _ => ?_
  have e1 : ∑ a, T a c l * (T i j a * x i * y j) * z c =
      (∑ a, T i j a * T a c l) * (x i * y j * z c) := by
    rw [sum_mul]; exact sum_congr rfl fun a _ => by ring
  have e2 : ∑ b, T i b l * x i * (T j c b * y j * z c) =
      (∑ b, T j c b * T i b l) * (x i * y j * z c) := by
    rw [sum_mul]; exact sum_congr rfl fun b _ => by ring
  rw [e1, e2, h]

/-- The ring structure on `StructAlg R T` for an associative product with a two-sided
identity `e`. -/
abbrev ring (e : StructAlg R T) (one_mul : ∀ x : StructAlg R T, e * x = x)
    (mul_one : ∀ x : StructAlg R T, x * e = x)
    (mul_assoc : ∀ x y z : StructAlg R T, x * y * z = x * (y * z)) : Ring (StructAlg R T) :=
  { (inferInstance : NonUnitalNonAssocRing (StructAlg R T)) with
    one := e
    one_mul := one_mul
    mul_one := mul_one
    mul_assoc := mul_assoc }

/-- The Lie ring structure on `StructAlg R T` whose bracket is the product, for an alternating
product that satisfies the Leibniz form of the Jacobi identity. -/
abbrev lieRing (lie_self : ∀ x : StructAlg R T, x * x = 0)
    (leibniz : ∀ x y z : StructAlg R T, x * (y * z) = x * y * z + y * (x * z)) :
    LieRing (StructAlg R T) :=
  { (inferInstance : AddCommGroup (StructAlg R T)) with
    bracket := (· * ·)
    add_lie := add_mul'
    lie_add := mul_add'
    lie_self := lie_self
    leibniz_lie := leibniz }

/-- The Lie algebra structure over `R` of the Lie ring `StructAlg.lieRing`. -/
abbrev lieAlgebra (lie_self : ∀ x : StructAlg R T, x * x = 0)
    (leibniz : ∀ x y z : StructAlg R T, x * (y * z) = x * y * z + y * (x * z)) :
    @LieAlgebra R (StructAlg R T) _ (lieRing lie_self leibniz) :=
  letI := lieRing lie_self leibniz
  { (inferInstance : Module R (StructAlg R T)) with
    lie_smul := fun r x y => mul_smul_comm r x y }

end StructAlg

/-! ### Bilinear and polynomial maps in coordinates -/

section Maps

variable {R : Type*} [CommRing R] {m n k : ℕ}

/-- The bilinear map `(x, y) ↦ T.eval x y` of a tensor `T` between coordinate spaces, whose
output coordinate `o` is `∑ i j, T i j o * x i * y j`. -/
def tensorBilin (T : Tensor m n k R) : (Fin m → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin k → R) :=
  LinearMap.mk₂ R T.eval
    (fun x x' y => funext fun o => by
      simp only [Tensor.eval, Pi.add_apply, mul_add, add_mul, sum_add_distrib])
    (fun c x y => funext fun o => by
      simp only [Tensor.eval, Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring)
    (fun x y y' => funext fun o => by
      simp only [Tensor.eval, Pi.add_apply, mul_add, sum_add_distrib])
    (fun c x y => funext fun o => by
      simp only [Tensor.eval, Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring)

/-- The value of `tensorBilin T` is the evaluation of `T`. -/
theorem tensorBilin_apply (T : Tensor m n k R) (x : Fin m → R) (y : Fin n → R) :
    tensorBilin T x y = T.eval x y := rfl

/-- The coordinate tensor of `tensorBilin T` in the standard bases is `T`. -/
theorem bilinearTensor_tensorBilin (T : Tensor m n k R) :
    bilinearTensor (Pi.basisFun R (Fin m)) (Pi.basisFun R (Fin n)) (Pi.basisFun R (Fin k))
      (tensorBilin T) = T := by
  funext i j o
  simp only [bilinearTensor, Pi.basisFun_apply, Pi.basisFun_repr, tensorBilin_apply,
    Tensor.eval_single]

variable {M P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]

/-- The coordinates of `x ↦ f x x` in the basis `bP`, for a bilinear map `f`, as polynomials in
the coordinates `X i` of `x` in the basis `bM`. For the product of an algebra this is its
squaring map. -/
noncomputable def diagonalPolynomial (bM : Basis (Fin m) R M) (bP : Basis (Fin k) R P)
    (f : M →ₗ[R] M →ₗ[R] P) : Fin k → MvPolynomial (Fin m) R :=
  fun o => ∑ i, ∑ j, C (bilinearTensor bM bM bP f i j o) * X i * X j

/-- Evaluating `diagonalPolynomial` at the coordinates of `x` gives the coordinates of `f x x`. -/
theorem eval_diagonalPolynomial (bM : Basis (Fin m) R M) (bP : Basis (Fin k) R P)
    (f : M →ₗ[R] M →ₗ[R] P) (x : M) (o : Fin k) :
    eval (bM.repr x) (diagonalPolynomial bM bP f o) = bP.repr (f x x) o := by
  conv_rhs => rw [← bM.sum_repr x]
  simp only [diagonalPolynomial, bilinearTensor, map_sum, map_mul, eval_C, eval_X, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.coe_finsetSum, Finsupp.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

end Maps

/-! ### Inverses as rational functions -/

/-- The coordinates of the inverse of the generic element `x = ∑ i, x i • b i` of a unital
algebra `A` with basis `b`, as rational functions of `x 0, …, x (d - 1)`: the solution `y` of
`x * y = 1`, given by the inverse of the matrix of multiplication by `x` applied to the
coordinates of `1`. -/
noncomputable def inverseRational {F A : Type*} [Field F] [Ring A] [Algebra F A] {d : ℕ}
    (b : Basis (Fin d) F A) : Fin d → StraightLine.Division.RatFun d F :=
  let M : Matrix (Fin d) (Fin d) (StraightLine.Division.RatFun d F) := Matrix.of fun o j =>
    ∑ i, algebraMap F _ (structureTensor b i j o) * StraightLine.Division.vars d F i
  M⁻¹.mulVec fun o => algebraMap F _ (b.repr 1 o)

/-! ### Quotients of polynomial rings -/

section Quotient

open Polynomial

variable {R : Type*} [CommRing R]

/-- The basis `1, x, …, x^(d - 1)` of `R[x] / (g)` for a polynomial `g` of degree at most `d`
whose coefficient of `x^d` is `1`, that is, a monic polynomial of degree `d`. Unlike the power
basis of Mathlib, it is indexed by `Fin d` also over the zero ring. -/
noncomputable def monicQuotientBasis (g : R[X]) (d : ℕ) (hdeg : g.degree ≤ d)
    (hcoeff : g.coeff d = 1) : Basis (Fin d) R (AdjoinRoot g) :=
  Basis.ofEquivFun
    { toFun := fun a i => (AdjoinRoot.modByMonicHom (monic_of_degree_le d hdeg hcoeff) a).coeff i
      invFun := fun c => AdjoinRoot.mk g (∑ i : Fin d, monomial i (c i))
      map_add' := fun a a' => funext fun i => by
        simp only [map_add, coeff_add, Pi.add_apply]
      map_smul' := fun c a => funext fun i => by
        simp only [map_smul, Polynomial.coeff_smul, Pi.smul_apply, RingHom.id_apply]
      left_inv := fun a => AdjoinRoot.induction_on g a fun f => by
        have hg := monic_of_degree_le d hdeg hcoeff
        refine (AdjoinRoot.mk_eq_mk.mpr ?_).symm
        simp only [AdjoinRoot.modByMonicHom_mk, sum_modByMonic_coeff hg hdeg]
        rw [modByMonic_eq_sub_mul_div f g, sub_sub_cancel]
        exact dvd_mul_right _ _
      right_inv := fun c => funext fun i => by
        nontriviality R
        have hg := monic_of_degree_le d hdeg hcoeff
        have hnat : g.natDegree = d :=
          natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_degree_le.mpr hdeg)
            (by rw [hcoeff]; exact one_ne_zero)
        simp only [AdjoinRoot.modByMonicHom_mk]
        rw [(modByMonic_eq_self_iff hg).mpr, finsetSum_coeff]
        · simp only [Polynomial.coeff_monomial, Fin.val_eq_val, Finset.sum_ite_eq', mem_univ,
            ↓reduceIte]
        · simp_rw [← Polynomial.C_mul_X_pow_eq_monomial]
          rw [degree_eq_natDegree hg.ne_zero, hnat]
          exact degree_sum_fin_lt _ }

/-- The `i`-th element of `monicQuotientBasis g d` is `x^i`. -/
theorem monicQuotientBasis_apply (g : R[X]) (d : ℕ) (hdeg : g.degree ≤ d)
    (hcoeff : g.coeff d = 1) (i : Fin d) :
    monicQuotientBasis g d hdeg hcoeff i = AdjoinRoot.root g ^ (i : ℕ) := by
  simp only [monicQuotientBasis, Basis.coe_ofEquivFun, LinearEquiv.coe_symm_mk']
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, monomial_zero_right])
    (fun h => absurd (mem_univ i) h), Pi.single_eq_same, monomial_one_right_eq_X_pow, map_pow,
    AdjoinRoot.mk_X]

/-- The coordinates of the class of `f` are the coefficients of the remainder of `f` on division by
`g`. -/
theorem monicQuotientBasis_repr_mk (g : R[X]) (d : ℕ) (hdeg : g.degree ≤ d)
    (hcoeff : g.coeff d = 1) (f : R[X]) (i : Fin d) :
    (monicQuotientBasis g d hdeg hcoeff).repr (AdjoinRoot.mk g f) i =
      (f %ₘ g).coeff i := by
  show (AdjoinRoot.modByMonicHom _ (AdjoinRoot.mk g f)).coeff i = _
  rw [AdjoinRoot.modByMonicHom_mk]

end Quotient

/-! ### Roots of unity -/

/-- `ω` is a principal `n`-th root of unity: `ω ^ n = 1`, and `∑ j < n, ω ^ (j * l) = 0` for
every `0 < l < n`. Over a field in which `n` is nonzero these are the primitive `n`-th roots of
unity. -/
def IsPrincipalRoot {R : Type*} [CommRing R] (ω : R) (n : ℕ) : Prop :=
  ω ^ n = 1 ∧ ∀ l, 0 < l → l < n → ∑ j ∈ range n, ω ^ (j * l) = 0

/-- In a domain, a primitive `n`-th root of unity is principal. -/
theorem IsPrincipalRoot.of_isPrimitiveRoot {R : Type*} [CommRing R] [IsDomain R] {ω : R} {n : ℕ}
    (h : IsPrimitiveRoot ω n) : IsPrincipalRoot ω n := by
  refine ⟨h.pow_eq_one, fun l hl hln => ?_⟩
  have hne : ω ^ l - 1 ≠ 0 := sub_ne_zero.mpr (h.pow_ne_one_of_pos_of_lt hl.ne' hln)
  have hgeom := geom_sum_mul (ω ^ l) n
  rw [← pow_mul, mul_comm l n, pow_mul, h.pow_eq_one, one_pow, sub_self] at hgeom
  have hsum : ∑ j ∈ range n, (ω ^ l) ^ j = 0 :=
    (mul_eq_zero.mp hgeom).resolve_right hne
  simpa only [← pow_mul, mul_comm l] using hsum

end Catalogue
