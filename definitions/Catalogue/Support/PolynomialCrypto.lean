import Catalogue.Basic
import Mathlib.RingTheory.AlgebraTower
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Nat.Bitwise

/-! Helpers shared by the polynomial quotients and the fields and rings of cryptography.

* `coordMul b S u v` multiplies two coordinate vectors with entries in a commutative
  `R`-algebra `S` by the structure constants of the basis `b`, and `coordPow b S u k` is the
  `k`-th power of `u` for this product. With `S` a polynomial ring and `u` a vector of variables,
  they give the coordinates of products and powers of generic elements as polynomials, and
  evaluating them at a point gives the coordinates of the products and powers of the element
  with those coordinates (`aeval_coordMul`, `coordMul_repr`, `coordPow_repr`).
* `mulMatrixPolynomial b` is the matrix of multiplication by the generic element, whose entries
  are linear forms in its coordinates; `normPolynomial b` is its determinant, and `traceForm b`
  takes an element to the trace of the matrix of multiplication by it.
* `inverseRational_spec` evaluates `inverseRational b` at an invertible element.
* `towerBasis bL bA` is the basis `bL i • bA j` of an algebra `A` over `L` over `K`, ordered first
  by `j` and then by `i`.
* `bitRev n k` reverses the `n`-bit binary expansion of `k`.
* `bitsEval y k` is `∑ k_i y^i` for the binary digits `k_i` of `k`, and `mulModBits` multiplies two
  bit strings modulo a binary polynomial, so that products in binary fields can be checked by
  computing with natural numbers (`bitsEval_mulModBits`). -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module

/-! ### Coordinates of products -/

section Coordinates

variable {R : Type*} [CommRing R] {d : ℕ}

/-- The product of two coordinate vectors `u` and `v` with entries in a commutative `R`-algebra
`S`, by the structure constants of the basis `b`: coordinate `o` is
`∑ i j, T i j o * u i * v j` with `T := structureTensor b`. -/
noncomputable def coordMul {A : Type*} [NonUnitalNonAssocRing A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] (b : Basis (Fin d) R A) (S : Type*) [CommRing S]
    [Algebra R S] (u v : Fin d → S) : Fin d → S :=
  fun o => ∑ i, ∑ j, algebraMap R S (structureTensor b i j o) * u i * v j

/-- The coordinates of `1` in the basis `b`, mapped to `S`. -/
noncomputable def coordOne {A : Type*} [Ring A] [Algebra R A] (b : Basis (Fin d) R A)
    (S : Type*) [CommRing S] [Algebra R S] : Fin d → S :=
  fun o => algebraMap R S (b.repr 1 o)

/-- The `k`-th power of the coordinate vector `u` for the product `coordMul b S`, with
`u^0 := 1` and `u^(k + 1) := u^k u`. -/
noncomputable def coordPow {A : Type*} [Ring A] [Algebra R A] (b : Basis (Fin d) R A)
    (S : Type*) [CommRing S] [Algebra R S] (u : Fin d → S) : ℕ → Fin d → S
  | 0 => coordOne b S
  | k + 1 => coordMul b S (coordPow b S u k) u

/-- The `k`-th power of `u` for the product `coordMul b S`, starting from the vector `e` (the
coordinates of an identity element): `u^0 := e` and `u^(k + 1) := u^k u`. -/
noncomputable def coordPowFrom {A : Type*} [NonUnitalNonAssocRing A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] (b : Basis (Fin d) R A) (S : Type*) [CommRing S]
    [Algebra R S] (e u : Fin d → S) : ℕ → Fin d → S
  | 0 => e
  | k + 1 => coordMul b S (coordPowFrom b S e u k) u

section NonUnital

variable {A : Type*} [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A]
  [IsScalarTower R A A] (b : Basis (Fin d) R A)

/-- Over `R` itself, `coordMul` multiplies the elements with the given coordinates. -/
theorem coordMul_repr (x y : A) : coordMul b R (b.repr x) (b.repr y) = b.repr (x * y) := by
  funext o
  conv_rhs => rw [← b.sum_repr x, ← b.sum_repr y]
  simp only [coordMul, structureTensor_apply, Algebra.algebraMap_self, RingHom.id_apply,
    sum_mul, mul_sum, smul_mul_smul_comm, map_sum, map_smul, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- An algebra homomorphism commutes with `coordMul`. -/
theorem map_coordMul {S S' : Type*} [CommRing S] [Algebra R S] [CommRing S'] [Algebra R S']
    (φ : S →ₐ[R] S') (u v : Fin d → S) (o : Fin d) :
    φ (coordMul b S u v o) = coordMul b S' (fun i => φ (u i)) (fun j => φ (v j)) o := by
  simp only [coordMul, map_sum, map_mul, AlgHom.commutes]

/-- Evaluating the polynomial coordinates of a product at `c` gives `coordMul` of the values. -/
theorem aeval_coordMul {σ : Type*} (c : σ → R) (u v : Fin d → MvPolynomial σ R) (o : Fin d) :
    aeval c (coordMul b (MvPolynomial σ R) u v o) =
      coordMul b R (fun i => aeval c (u i)) (fun j => aeval c (v j)) o :=
  map_coordMul b (aeval c) u v o

/-- Evaluating the polynomial coordinates of a product at `c` gives `coordMul` of the values. -/
theorem eval_coordMul {σ : Type*} (c : σ → R) (u v : Fin d → MvPolynomial σ R) (o : Fin d) :
    eval c (coordMul b (MvPolynomial σ R) u v o) =
      coordMul b R (fun i => eval c (u i)) (fun j => eval c (v j)) o := by
  simp only [← coe_aeval_eq_eval]
  exact aeval_coordMul b c u v o

end NonUnital

section Unital

variable {A : Type*} [Ring A] [Algebra R A] (b : Basis (Fin d) R A)

/-- An algebra homomorphism commutes with `coordPow`. -/
theorem map_coordPow {S S' : Type*} [CommRing S] [Algebra R S] [CommRing S'] [Algebra R S']
    (φ : S →ₐ[R] S') (u : Fin d → S) (k : ℕ) (o : Fin d) :
    φ (coordPow b S u k o) = coordPow b S' (fun i => φ (u i)) k o := by
  induction k generalizing o with
  | zero => simp only [coordPow, coordOne, AlgHom.commutes]
  | succ k ih =>
    simp only [coordPow]
    rw [map_coordMul]
    simp only [ih]

/-- Evaluating the polynomial coordinates of a power at `c` gives `coordPow` of the values. -/
theorem aeval_coordPow {σ : Type*} (c : σ → R) (u : Fin d → MvPolynomial σ R) (k : ℕ)
    (o : Fin d) :
    aeval c (coordPow b (MvPolynomial σ R) u k o) = coordPow b R (fun i => aeval c (u i)) k o :=
  map_coordPow b (aeval c) u k o

/-- Over `R` itself, `coordOne` gives the coordinates of `1`. -/
theorem coordOne_repr : coordOne b R = b.repr 1 := by
  funext o
  simp only [coordOne, Algebra.algebraMap_self, RingHom.id_apply]

/-- Over `R` itself, `coordPow` gives the coordinates of the power. -/
theorem coordPow_repr (x : A) (k : ℕ) : coordPow b R (b.repr x) k = b.repr (x ^ k) := by
  induction k with
  | zero => rw [coordPow, coordOne_repr, pow_zero]
  | succ k ih => rw [coordPow, ih, coordMul_repr, pow_succ]

end Unital

end Coordinates

/-! ### Associators -/

/-- The associator `(x, y, z) ↦ (xy)z - x(yz)` of an algebra `A` over `R`, as a trilinear map. -/
noncomputable def associatorMap (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] : A →ₗ[R] A →ₗ[R] A →ₗ[R] A :=
  (LinearMap.mul R A).compr₂ (LinearMap.mul R A) -
    (LinearMap.llcomp R A A A).compl₁₂ (LinearMap.mul R A) (LinearMap.mul R A)

/-- The value of the associator map is `(xy)z - x(yz)`. -/
theorem associatorMap_apply {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] (x y z : A) :
    associatorMap R A x y z = x * y * z - x * (y * z) := by
  simp [associatorMap]

/-! ### Norm, trace, and inverse -/

section NormTrace

variable {R : Type*} [CommRing R] {d : ℕ} {A : Type*} [Ring A] [Algebra R A]

/-- The matrix of multiplication by the generic element `x = ∑ i, X i • b i`: its column `j`
holds the coordinates of `x * b j`, so that its entry `(o, j)` is `∑ i, T i j o * X i` with
`T := structureTensor b`. -/
noncomputable def mulMatrixPolynomial (b : Basis (Fin d) R A) :
    Matrix (Fin d) (Fin d) (MvPolynomial (Fin d) R) :=
  Matrix.of fun o j => ∑ i, C (structureTensor b i j o) * X i

/-- The norm of the generic element, the determinant of the matrix of multiplication by it, as a
polynomial in its coordinates. -/
noncomputable def normPolynomial (b : Basis (Fin d) R A) : Fin 1 → MvPolynomial (Fin d) R :=
  fun _ => (mulMatrixPolynomial b).det

/-- The trace form `a ↦ tr(M_a)`, where `M_a` is the matrix of multiplication by `a` in the basis
`b`, as a linear map to `R` with one coordinate. -/
noncomputable def traceForm (b : Basis (Fin d) R A) : A →ₗ[R] (Fin 1 → R) :=
  LinearMap.pi fun _ =>
    Matrix.traceLinearMap (Fin d) R R ∘ₗ (LinearMap.toMatrix b b).toLinearMap ∘ₗ
      LinearMap.mul R A

/-- The trace form adds the diagonal coordinates `(b.repr (a * b j)) j`. -/
theorem traceForm_apply (b : Basis (Fin d) R A) (a : A) (o : Fin 1) :
    traceForm b a o = ∑ j, b.repr (a * b j) j := by
  simp [traceForm, Matrix.trace, LinearMap.toMatrix_apply]

/-- Evaluating the matrix of the generic element at the coordinates of `x` gives the matrix of
multiplication by `x`. -/
theorem map_mulMatrixPolynomial (b : Basis (Fin d) R A) (x : A) :
    (mulMatrixPolynomial b).map (aeval (b.repr x)) =
      LinearMap.toMatrix b b (LinearMap.mulLeft R x) := by
  ext o j
  rw [LinearMap.toMatrix_apply, LinearMap.mulLeft_apply]
  conv_rhs => rw [← b.sum_repr x]
  simp only [mulMatrixPolynomial, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul,
    aeval_C, aeval_X, Algebra.algebraMap_self, RingHom.id_apply, structureTensor_apply,
    sum_mul, smul_mul_assoc, Finsupp.coe_finsetSum, Finset.sum_apply, map_smul,
    Finsupp.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun i _ => mul_comm _ _

/-- Evaluating the norm polynomial at the coordinates of `x` gives the determinant of the
matrix of multiplication by `x`. -/
theorem aeval_normPolynomial (b : Basis (Fin d) R A) (x : A) (o : Fin 1) :
    aeval (b.repr x) (normPolynomial b o) =
      (LinearMap.toMatrix b b (LinearMap.mulLeft R x)).det := by
  rw [normPolynomial, ← map_mulMatrixPolynomial, ← AlgHom.coe_toRingHom, RingHom.map_det]
  rfl

/-- At an element `x` with a two-sided inverse `y`, the rational inverse `inverseRational b` is
`N / D` with polynomials `N` and `D` such that `D` does not vanish at the coordinates of `x` and
`N` takes there the value `D(x)` times the coordinates of `y`. -/
theorem inverseRational_spec {F : Type*} [Field F] {A : Type*} [Ring A] [Algebra F A]
    (b : Basis (Fin d) F A) (x y : A) (hxy : x * y = 1) (hyx : y * x = 1) :
    let P := mulMatrixPolynomial b
    let N := P.adjugate.mulVec fun o => C (b.repr 1 o)
    (∀ k, inverseRational b k =
        algebraMap _ (StraightLine.Division.RatFun d F) (N k) / algebraMap _ _ P.det) ∧
      aeval (b.repr x) P.det ≠ 0 ∧
      ∀ k, aeval (b.repr x) (N k) = aeval (b.repr x) P.det * b.repr y k := by
  intro P N
  set L := LinearMap.toMatrix b b (LinearMap.mulLeft F x)
  set L' := LinearMap.toMatrix b b (LinearMap.mulLeft F y)
  have hLL' : L * L' = 1 := by
    rw [← LinearMap.toMatrix_mul, Module.End.mul_eq_comp, ← LinearMap.mulLeft_mul, hxy,
      LinearMap.mulLeft_one, LinearMap.toMatrix_id]
  have hL'L : L' * L = 1 := by
    rw [← LinearMap.toMatrix_mul, Module.End.mul_eq_comp, ← LinearMap.mulLeft_mul, hyx,
      LinearMap.mulLeft_one, LinearMap.toMatrix_id]
  have hmap : P.map (aeval (b.repr x)) = L := map_mulMatrixPolynomial b x
  have hdetmap : aeval (b.repr x) P.det = L.det := by
    rw [← hmap, ← AlgHom.coe_toRingHom, RingHom.map_det]
    rfl
  have hdet : L.det ≠ 0 := fun h => by
    have := congrArg Matrix.det hLL'
    rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hadj : L.adjugate = L.det • L' := by
    calc L.adjugate = L' * L * L.adjugate := by rw [hL'L, Matrix.one_mul]
      _ = L' * (L * L.adjugate) := Matrix.mul_assoc _ _ _
      _ = _ := by rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  refine ⟨fun k => ?_, hdetmap ▸ hdet, fun k => ?_⟩
  · have hM : (Matrix.of fun o j => ∑ i, algebraMap F (StraightLine.Division.RatFun d F)
          (structureTensor b i j o) * StraightLine.Division.vars d F i) =
        P.map (algebraMap _ (StraightLine.Division.RatFun d F)) := by
      ext o j
      simp [P, mulMatrixPolynomial, StraightLine.Division.vars,
        IsScalarTower.algebraMap_apply F (MvPolynomial (Fin d) F)
          (StraightLine.Division.RatFun d F)]
    have hv : (fun o => algebraMap F (StraightLine.Division.RatFun d F) (b.repr 1 o)) =
        algebraMap (MvPolynomial (Fin d) F) (StraightLine.Division.RatFun d F) ∘
          fun o => C (b.repr 1 o) := by
      funext o
      simp [IsScalarTower.algebraMap_apply F (MvPolynomial (Fin d) F)
        (StraightLine.Division.RatFun d F)]
    simp only [inverseRational]
    rw [hM, Matrix.inv_def, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.map_adjugate,
      Ring.inverse_eq_inv', Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hv,
      RingHom.mapMatrix_apply, ← RingHom.map_mulVec, div_eq_inv_mul]
  · have e1 : aeval (b.repr x) (N k) =
        (P.map (aeval (b.repr x))).adjugate.mulVec (b.repr 1) k := by
      simp only [N]
      rw [← AlgHom.coe_toRingHom, RingHom.map_mulVec, ← RingHom.mapMatrix_apply,
        RingHom.map_adjugate, RingHom.mapMatrix_apply]
      congr 2
      funext o
      simp
    have h1 : L'.mulVec (b.repr 1) = b.repr y := by
      rw [LinearMap.toMatrix_mulVec_repr, LinearMap.mulLeft_apply, mul_one]
    rw [e1, hmap, hadj, Matrix.smul_mulVec, h1, Pi.smul_apply, smul_eq_mul, hdetmap]

/-- The rational inverse is a formal inverse: the product of the generic element
`x = ∑ i, X i • b i` with the element whose coordinates are `inverseRational b` has the coordinates
of `1`, as rational functions. -/
theorem coordMul_vars_inverseRational {F : Type*} [Field F] {A : Type*} [Ring A] [Algebra F A]
    (b : Basis (Fin d) F A) :
    coordMul b (StraightLine.Division.RatFun d F) (StraightLine.Division.vars d F)
      (inverseRational b) = coordOne b (StraightLine.Division.RatFun d F) := by
  set K := StraightLine.Division.RatFun d F
  set M : Matrix (Fin d) (Fin d) K := Matrix.of fun o j =>
    ∑ i, algebraMap F K (structureTensor b i j o) * StraightLine.Division.vars d F i with hM
  have hMP : M = (mulMatrixPolynomial b).map (algebraMap _ K) := by
    ext o j
    simp [hM, mulMatrixPolynomial, StraightLine.Division.vars,
      IsScalarTower.algebraMap_apply F (MvPolynomial (Fin d) F) K]
    rfl
  have hdet : M.det ≠ 0 := by
    rw [hMP, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    refine (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin d) F) K)).mpr ?_
    intro h
    have e := aeval_normPolynomial b 1 0
    rw [normPolynomial, h, map_zero, LinearMap.mulLeft_one, LinearMap.toMatrix_id,
      Matrix.det_one] at e
    exact zero_ne_one e
  have hinv : inverseRational b = M⁻¹.mulVec (coordOne b K) := rfl
  have hmul : ∀ v : Fin d → K, coordMul b K (StraightLine.Division.vars d F) v = M.mulVec v := by
    intro v
    funext o
    simp only [coordMul, hM, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hmul, hinv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec]

end NormTrace

/-! ### Bases of towers -/

section Tower

/-- The basis `bL i • bA j` of an `L`-algebra `A`, where `L` is a `K`-algebra with basis `bL`,
ordered first by `j` and then by `i`: the element `bL i • bA j` has index `m * j + i`. -/
noncomputable def towerBasis {K L A : Type*} [CommRing K] [CommRing L] [Ring A] [Algebra K L]
    [Algebra L A] [Module K A] [IsScalarTower K L A] {m n : ℕ} (bL : Basis (Fin m) K L)
    (bA : Basis (Fin n) L A) : Basis (Fin (n * m)) K A :=
  (bL.smulTower bA).reindex ((Equiv.prodComm _ _).trans finProdFinEquiv)

/-- The element of `towerBasis bL bA` of index `m * j + i` is `bL i • bA j`. -/
theorem towerBasis_apply {K L A : Type*} [CommRing K] [CommRing L] [Ring A] [Algebra K L]
    [Algebra L A] [Module K A] [IsScalarTower K L A] {m n : ℕ} (bL : Basis (Fin m) K L)
    (bA : Basis (Fin n) L A) (i : Fin m) (j : Fin n) :
    towerBasis bL bA (finProdFinEquiv (j, i)) = bL i • bA j := by
  simp [towerBasis]

/-- The coordinate of `a` at index `m * j + i` of `towerBasis bL bA` is the coordinate `i` of the
coordinate `j` of `a`. -/
theorem towerBasis_repr {K L A : Type*} [CommRing K] [CommRing L] [Ring A] [Algebra K L]
    [Algebra L A] [Module K A] [IsScalarTower K L A] {m n : ℕ} (bL : Basis (Fin m) K L)
    (bA : Basis (Fin n) L A) (a : A) (i : Fin m) (j : Fin n) :
    (towerBasis bL bA).repr a (finProdFinEquiv (j, i)) = bL.repr (bA.repr a j) i := by
  simp [towerBasis]

end Tower

/-! ### Encoding by a generator polynomial -/

/-- Multiplication of a message `u = ∑ i < k, u_i x^i` by a fixed polynomial `g`, as a linear map
to the first `n` coefficients of `ug`: coefficient `j` is `∑ i + l = j, u_i g_l`, the matrix with
entry `(j, i)` equal to `g_{j-i}` for `i ≤ j` and `0` otherwise. -/
noncomputable def polyMulEncoding {K : Type*} [CommRing K] (g : Polynomial K) (k n : ℕ) :
    (Fin k → K) →ₗ[K] (Fin n → K) :=
  (Matrix.of fun (j : Fin n) (i : Fin k) => if (i : ℕ) ≤ j then g.coeff (j - i) else 0).mulVecLin

/-! ### Bit reversal -/

/-- `BitRev_n(k)`, the integer whose `n`-bit binary expansion is that of `k` reversed:
`∑ t < n, k_t 2^(n - 1 - t)` for the binary digits `k_t` of `k`. -/
def bitRev (n k : ℕ) : ℕ :=
  ∑ t ∈ range n, if k.testBit t then 2 ^ (n - 1 - t) else 0

/-! ### Bit strings in binary fields -/

section Bits

variable {A : Type*} [CommRing A]

/-- The element `∑ k_i y^i` for the binary digits `k_i` of `k`, defined by `bitsEval y 0 := 0` and
`bitsEval y k := (k mod 2) + y * bitsEval y (k / 2)`. -/
def bitsEval (y : A) (k : ℕ) : A :=
  if k = 0 then 0 else (if k % 2 = 1 then 1 else 0) + y * bitsEval y (k / 2)
decreasing_by omega

/-- The recursion of `bitsEval`, which also holds at `0`. -/
theorem bitsEval_eq (y : A) (k : ℕ) :
    bitsEval y k = (if k % 2 = 1 then 1 else 0) + y * bitsEval y (k / 2) := by
  rw [bitsEval]
  split_ifs with h0 h1
  · omega
  · subst h0
    rw [bitsEval]
    simp
  · rfl
  · rfl

theorem bitsEval_zero (y : A) : bitsEval y 0 = 0 := by
  rw [bitsEval]
  simp

/-- `bitsEval y k` is `∑ k_i y^i` over the binary digits of `k` below `N`, for `k < 2^N`. -/
theorem bitsEval_eq_sum (y : A) (N k : ℕ) (hk : k < 2 ^ N) :
    bitsEval y k = ∑ i ∈ range N, if k.testBit i then y ^ i else 0 := by
  induction N generalizing k with
  | zero =>
    obtain rfl : k = 0 := by simpa using hk
    simp [bitsEval_zero]
  | succ N ih =>
    rw [bitsEval_eq, ih (k / 2) (by rw [pow_succ] at hk; omega), sum_range_succ', mul_sum]
    rw [add_comm]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      rw [Nat.testBit_succ]
      split_ifs <;> ring
    · simp [Nat.testBit_zero]

/-- `bitsEval y 1 = 1`. -/
theorem bitsEval_one (y : A) : bitsEval y 1 = 1 := by
  rw [bitsEval_eq]
  simp [bitsEval_zero]

/-- `bitsEval y (2^k a + c) = y^k bitsEval y a + bitsEval y c` for `c < 2^k`. -/
theorem bitsEval_two_pow_mul_add (y : A) (k a c : ℕ) (hc : c < 2 ^ k) :
    bitsEval y (2 ^ k * a + c) = y ^ k * bitsEval y a + bitsEval y c := by
  induction k generalizing c with
  | zero =>
    obtain rfl : c = 0 := by simpa using hc
    simp [bitsEval_zero]
  | succ k ih =>
    rw [bitsEval_eq, bitsEval_eq y c]
    have h1 : (2 ^ (k + 1) * a + c) % 2 = c % 2 := by
      rw [pow_succ, Nat.add_mod, mul_comm (2 ^ k), mul_assoc, Nat.mul_mod_right, zero_add,
        Nat.mod_mod]
    have h2 : (2 ^ (k + 1) * a + c) / 2 = 2 ^ k * a + c / 2 := by
      rw [pow_succ, mul_comm (2 ^ k) 2, mul_assoc]
      omega
    rw [h1, h2, ih (c / 2) (by rw [pow_succ] at hc; omega)]
    ring

/-- For a basis `b` with `b i = y^i`, `bitsEval y k` is the element whose coordinate `i` is the
binary digit `i` of `k`, for `k < 2^n`. -/
theorem bitsEval_eq_equivFun_symm {n : ℕ} [Algebra (ZMod 2) A] (b : Basis (Fin n) (ZMod 2) A)
    (y : A) (hb : ∀ i, b i = y ^ (i : ℕ)) (k : ℕ) (hk : k < 2 ^ n) :
    bitsEval y k = b.equivFun.symm fun i => if k.testBit i then 1 else 0 := by
  rw [bitsEval_eq_sum y n k hk, Basis.equivFun_symm_apply, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hb]
  split_ifs <;> simp

/-- `bitsEval` takes exclusive or to addition when `2 = 0`. -/
theorem bitsEval_xor (y : A) (h2 : (2 : A) = 0) (a c : ℕ) :
    bitsEval y (a ^^^ c) = bitsEval y a + bitsEval y c := by
  induction a using Nat.strong_induction_on generalizing c with
  | _ a ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [bitsEval_zero]
    rw [bitsEval_eq y (a ^^^ c), bitsEval_eq y a, bitsEval_eq y c]
    have hdiv : (a ^^^ c) / 2 = a / 2 ^^^ c / 2 := by
      simp only [← Nat.shiftRight_one, Nat.shiftRight_xor_distrib]
    rw [hdiv, ih (a / 2) (by omega)]
    have hmod : (a ^^^ c) % 2 = (a % 2 + c % 2) % 2 := by
      have h := Nat.xor_mod_two_eq (m := a) (n := c)
      omega
    rw [hmod]
    rcases Nat.mod_two_eq_zero_or_one a with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one c with h' | h' <;>
      simp only [h, h'] <;> norm_num <;> first | ring1 | linear_combination (-1 : A) * h2

/-- `bitsEval` takes doubling to multiplication by `y`. -/
theorem bitsEval_two_mul (y : A) (a : ℕ) : bitsEval y (2 * a) = y * bitsEval y a := by
  rw [bitsEval_eq]
  simp [Nat.mul_mod_right, Nat.mul_div_cancel_left a two_pos]

/-- Multiplication of the bit string `b` by `y` modulo the polynomial whose bit string is `g`, of
degree `n`: shift `b` by one place and, if the bit of `y^n` is set, add `g`. -/
def xtimeBits (n g b : ℕ) : ℕ :=
  if (2 * b).testBit n then 2 * b ^^^ g else 2 * b

/-- The product of the bit strings `a` and `b` modulo the polynomial with bit string `g` of
degree `n`, from the `fuel` lowest bits of `a`: for each bit of `a`, add `b` if it is set, and
multiply `b` by `y`. -/
def mulModBits (n g : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, a, b => (if a % 2 = 1 then b else 0) ^^^ mulModBits n g fuel (a / 2) (xtimeBits n g b)

/-- `bitsEval` of a bit string modulo `2^fuel`. -/
theorem bitsEval_mod_two_pow (y : A) (fuel a : ℕ) :
    bitsEval y (a % 2 ^ (fuel + 1)) =
      (if a % 2 = 1 then 1 else 0) + y * bitsEval y (a / 2 % 2 ^ fuel) := by
  rw [bitsEval_eq, pow_succ', Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self]

/-- If `bitsEval y g = 0`, then `xtimeBits` is multiplication by `y`. -/
theorem bitsEval_xtimeBits (y : A) (h2 : (2 : A) = 0) (n g b : ℕ) (hg : bitsEval y g = 0) :
    bitsEval y (xtimeBits n g b) = y * bitsEval y b := by
  unfold xtimeBits
  split_ifs
  · rw [bitsEval_xor y h2, hg, add_zero, bitsEval_two_mul]
  · rw [bitsEval_two_mul]

/-- If `bitsEval y g = 0`, then `mulModBits` multiplies, for the `fuel` lowest bits of `a`. -/
theorem bitsEval_mulModBits (y : A) (h2 : (2 : A) = 0) (n g : ℕ) (hg : bitsEval y g = 0)
    (fuel a b : ℕ) :
    bitsEval y (mulModBits n g fuel a b) = bitsEval y (a % 2 ^ fuel) * bitsEval y b := by
  induction fuel generalizing a b with
  | zero => simp [mulModBits, bitsEval_zero, Nat.mod_one]
  | succ fuel ih =>
    rw [mulModBits, bitsEval_xor y h2, ih, bitsEval_xtimeBits y h2 n g b hg, bitsEval_mod_two_pow]
    split_ifs
    · ring
    · rw [bitsEval_zero]
      ring

end Bits

end Catalogue
