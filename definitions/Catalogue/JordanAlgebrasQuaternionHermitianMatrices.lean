import Catalogue.Support.JordanNonassociative
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Polynomial.Coeff

/-! The real Jordan algebras of quaternion Hermitian matrices and their maps: O000411 (Real Jordan
algebras of quaternion Hermitian matrices), M001626 (Jordan product of quaternion Hermitian
matrices), M001627 (Quaternion Hermitian matrix Jordan algebra squaring), M001628 (Quaternion
Hermitian matrix Jordan algebra quadratic representation), M001629 (Quaternion Hermitian matrix
Jordan algebra trace), M001630 (Quaternion Hermitian matrix Jordan algebra determinant), and M001631
(Quaternion Hermitian matrix Jordan algebra inverse).

The records take the real numbers as base field and the real quaternions `ℍ`. The definitions are
stated over every field `F`, with Mathlib's quaternions `ℍ[F]` (`i^2 = j^2 = -1`, `ij = k`) in place
of `ℍ`; for `F = ℝ` they are the records' algebra and maps. The algebra `H_n(ℍ[F])` of Hermitian `n
× n` matrices over `ℍ[F]` with the product `X ∘ Y := (XY + YX) / 2` is given by its structure
constants in the basis `E_pp`, then `E_pq + E_qp`, then `i E_pq - i E_qp`, then `j E_pq - j E_qp`,
then `k E_pq - k E_qp`, each for `p < q` in lexicographic order: the positions of
`hermitianPosition` with the units `1, i, j, k`. The coordinates of a Hermitian matrix in this basis
are its real diagonal entries and then the four components of its entries above the diagonal, one
component at a time, and `toMatrix` gives the Hermitian matrix with given coordinates over every
commutative ring. The determinant is the Moore determinant `mooreDet`, and `mooreDet_map` and
`toMatrix_map` say that both commute with ring homomorphisms of the coefficients. In the product,
`1/2` is `2⁻¹`, so that over a field of characteristic `2` the product is zero and the identities `x
∘ x = xx` and `U_x y = xyx` stated below fail; they hold whenever `2` is invertible, in particular
over `ℝ`. Polynomial and rational maps take as variables the coordinates of their inputs in this
basis, all coordinates of the first input and then those of the second. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module Quaternion

namespace JordanAlgebrasQuaternionHermitianMatrices

/-- The units `1, i, j, k` of `ℍ[R]`, for `t = 0, 1, 2` and `t ≥ 3`. -/
def unit (R : Type*) [CommRing R] (t : ℕ) : ℍ[R] :=
  if t = 0 then 1 else if t = 1 then ⟨0, 1, 0, 0⟩ else if t = 2 then ⟨0, 0, 1, 0⟩ else ⟨0, 0, 0, 1⟩

/-- The coefficient of the unit `1, i, j`, or `k` (for `t = 0, 1, 2`, or `t ≥ 3`) in `q ∈ ℍ[R]`. -/
def component (R : Type*) [CommRing R] (t : ℕ) (q : ℍ[R]) : R :=
  if t = 0 then q.re else if t = 1 then q.imI else if t = 2 then q.imJ else q.imK

/-- The basis element with index `a` of `H_n(ℍ[R])`: `E_pp` for `a = p < n`, and then
`u E_pq + ū E_qp` for the pairs `p < q` and the units `u = 1, i, j, k` in turn. -/
def basisMatrix (n : ℕ) (R : Type*) [CommRing R] (a : ℕ) : Matrix (Fin n) (Fin n) ℍ[R] :=
  hermitianBasisMatrix n (unit R) star a

/-- The coordinate with index `c` of a Hermitian matrix `M` over `ℍ[R]`: the real diagonal entry
`M_pp`
for `c = p < n`, and then the components along `1, i, j, k` of the entries `M_pq`, `p < q`. -/
def coord (n : ℕ) (R : Type*) [CommRing R] (c : ℕ) (M : Matrix (Fin n) (Fin n) ℍ[R]) : R :=
  hermitianCoord n (component R) c M

/-- The Hermitian matrix `∑ a, x a • E_a` with coordinates `x` in the basis of `H_n(ℍ[R])`, over a
commutative ring `R`. -/
noncomputable def toMatrix (n : ℕ) (R : Type*) [CommRing R] :
    (Fin (n * (2 * n - 1)) → R) →ₗ[R] Matrix (Fin n) (Fin n) ℍ[R] :=
  Fintype.linearCombination R fun a => basisMatrix n R a

/-- The structure constants of `H_n(ℍ[F])` in its basis: the coordinates of
`E_a ∘ E_b = (E_a E_b + E_b E_a) / 2`. -/
def tensor (n : ℕ) (F : Type*) [Field F] :
    Tensor (n * (2 * n - 1)) (n * (2 * n - 1)) (n * (2 * n - 1)) F :=
  fun a b c => coord n F c ((2 : F)⁻¹ •
    (basisMatrix n F a * basisMatrix n F b + basisMatrix n F b * basisMatrix n F a))

/-- The length `k` of the cycle `(i, π i, …, π^(k-1) i)` of a permutation `π` through `i`: the
least `k ≥ 1` with `π^k i = i`, which is at most `n`. -/
def cycleLength {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  ((List.range n).find? fun k => (π ^ (k + 1)) i = i).getD 0 + 1

/-- `i` is the least element of its cycle `(i, π i, π^2 i, …)` under `π`. -/
def IsCycleMin {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : Prop :=
  ∀ t : Fin n, i ≤ (π ^ (t : ℕ)) i

instance {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : Decidable (IsCycleMin π i) :=
  inferInstanceAs (Decidable (∀ t : Fin n, i ≤ (π ^ (t : ℕ)) i))

/-- The quaternion product `x_{c_1 c_2} x_{c_2 c_3} ⋯ x_{c_k c_1}` along the cycle
`c = (c_1, …, c_k) := (i, π i, …, π^(k-1) i)` of `π` through `i`, for a matrix `x` over `ℍ[R]`. -/
def cycleProduct {R : Type*} [CommRing R] {n : ℕ} (x : Matrix (Fin n) (Fin n) ℍ[R])
    (π : Equiv.Perm (Fin n)) (i : Fin n) : ℍ[R] :=
  ((List.range (cycleLength π i)).map fun t => x ((π ^ t) i) ((π ^ (t + 1)) i)).prod

/-- The sum `∑_π sgn(π) ∏_{c ∈ π} Re(x_{c_1c_2} x_{c_2c_3} ⋯ x_{c_kc_1})` for an `n × n` matrix `x`
over `ℍ[R]`, where `π` runs through the permutations of `{1, …, n}`, `c` through the cycles of `π`,
fixed points included, and each cycle is written from its least element `c_1`. For a Hermitian
matrix `x` it is Moore's determinant, and the choice of `c_1` does not matter; for other matrices
the value can depend on that choice. -/
def mooreDet {R : Type*} [CommRing R] {n : ℕ} (x : Matrix (Fin n) (Fin n) ℍ[R]) : R :=
  ∑ π : Equiv.Perm (Fin n), ((Equiv.Perm.sign π : ℤ) : R) *
    ∏ i ∈ univ.filter (IsCycleMin π), (cycleProduct x π i).re

section Map

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The ring homomorphism `ℍ[R] → ℍ[S]` that applies `f` to the four components. -/
def qmap (f : R →+* S) : ℍ[R] →+* ℍ[S] where
  toFun q := ⟨f q.re, f q.imI, f q.imJ, f q.imK⟩
  map_one' := by ext <;> simp
  map_mul' p q := by ext <;> simp <;> ring
  map_zero' := by ext <;> simp
  map_add' p q := by ext <;> simp

/-- The Moore determinant commutes with ring homomorphisms of the coefficients. -/
theorem mooreDet_map (f : R →+* S) {n : ℕ} (x : Matrix (Fin n) (Fin n) ℍ[R]) :
    f (mooreDet x) = mooreDet (x.map (qmap f)) := by
  simp only [mooreDet, cycleProduct, map_sum, map_mul, map_intCast, map_prod, Matrix.map_apply]
  refine Finset.sum_congr rfl fun π _ => congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
  change (qmap f (List.map _ _).prod).re = _
  rw [map_list_prod, List.map_map]
  rfl

/-- The Hermitian matrix with given coordinates commutes with ring homomorphisms. -/
theorem toMatrix_map (f : R →+* S) (n : ℕ) (x : Fin (n * (2 * n - 1)) → R) :
    (toMatrix n R x).map (qmap f) = toMatrix n S fun a => f (x a) := by
  have hu : ∀ t, qmap f (unit R t) = unit S t := fun t => by
    simp only [unit]
    split_ifs <;> ext <;> simp [qmap]
  have hs : ∀ q : ℍ[R], qmap f (star q) = star (qmap f q) := fun q => by
    ext <;> simp [qmap]
  have hsm : ∀ (r : R) (q : ℍ[R]), qmap f (r • q) = f r • qmap f q := fun r q => by
    ext <;> simp [qmap]
  refine Matrix.ext fun i j => ?_
  simp only [toMatrix, Fintype.linearCombination_apply, Matrix.map_apply, Matrix.sum_apply,
    Matrix.smul_apply, map_sum, hsm, basisMatrix, hermitianBasisMatrix, apply_ite (qmap f), hu,
    hs, map_zero]

end Map

end JordanAlgebrasQuaternionHermitianMatrices

/-- The Jordan algebra `H_n(ℍ[F])` of the Hermitian `n × n` matrices over the quaternions `ℍ[F]`,
as a vector space over the field `F`, with the symmetrized product `X ∘ Y := (XY + YX) / 2`; for
`F = ℝ` it is the real Jordan algebra `H_n(ℍ)` of quaternion Hermitian matrices. -/
abbrev JordanAlgebrasQuaternionHermitianMatrices (n : ℕ) (F : Type*) [Field F] : Type _ :=
  StructAlg F (JordanAlgebrasQuaternionHermitianMatrices.tensor n F)

/-- The basis `E_pp`, then `E_pq + E_qp`, `i E_pq - i E_qp`, `j E_pq - j E_qp`, and
`k E_pq - k E_qp`, each for `p < q` in lexicographic order, of `H_n(ℍ[F])`. -/
noncomputable def JordanAlgebrasQuaternionHermitianMatrices.basis (n : ℕ) (F : Type*) [Field F] :
    Basis (Fin (n * (2 * n - 1))) F (JordanAlgebrasQuaternionHermitianMatrices n F) :=
  StructAlg.basis

/-- The Jordan product of `H_n(ℍ[F])`, the bilinear map `(x, y) ↦ x ∘ y = (xy + yx) / 2`. -/
noncomputable def quaternionHermitianMatrixJordanProduct (n : ℕ) (F : Type*) [Field F] :
    JordanAlgebrasQuaternionHermitianMatrices n F →ₗ[F]
      JordanAlgebrasQuaternionHermitianMatrices n F →ₗ[F]
        JordanAlgebrasQuaternionHermitianMatrices n F :=
  LinearMap.mul F (JordanAlgebrasQuaternionHermitianMatrices n F)

/-- Squaring in `H_n(ℍ[F])`, `x ↦ x^2 := x ∘ x`, which is the matrix square `xx` when `2` is
invertible:
the coordinates of `x^2` as polynomials in the coordinates of `x`. -/
noncomputable def quaternionHermitianMatrixJordanSquaring (n : ℕ) (F : Type*) [Field F] :
    Fin (n * (2 * n - 1)) → MvPolynomial (Fin (n * (2 * n - 1))) F :=
  diagonalPolynomial (JordanAlgebrasQuaternionHermitianMatrices.basis n F)
    (JordanAlgebrasQuaternionHermitianMatrices.basis n F)
    (LinearMap.mul F (JordanAlgebrasQuaternionHermitianMatrices n F))

/-- The quadratic representation `U_x y := 2x ∘ (x ∘ y) - x^2 ∘ y` of `H_n(ℍ[F])`, which is `xyx`
when
`2` is invertible: the coordinates of `U_x y` as polynomials in the coordinates of `x` and then of
`y`. -/
noncomputable def quaternionHermitianMatrixJordanQuadraticRepresentation (n : ℕ) (F : Type*)
    [Field F] :
    Fin (n * (2 * n - 1)) → MvPolynomial (Fin (n * (2 * n - 1) + n * (2 * n - 1))) F :=
  quadraticRepresentationPolynomial (JordanAlgebrasQuaternionHermitianMatrices.basis n F)

/-- The trace `tr(x) := ∑ p, x_pp` of a Hermitian matrix `x` in `H_n(ℍ[F])`, the sum of its
diagonal entries, which are in `F`: the real part of the matrix trace, as a vector with one
coordinate. -/
noncomputable def quaternionHermitianMatrixJordanTrace (n : ℕ) (F : Type*) [Field F] :
    JordanAlgebrasQuaternionHermitianMatrices n F →ₗ[F] (Fin 1 → F) :=
  LinearMap.pi fun _ => QuaternionAlgebra.reₗ (-1) 0 (-1) ∘ₗ
    Matrix.traceLinearMap (Fin n) F ℍ[F] ∘ₗ
    JordanAlgebrasQuaternionHermitianMatrices.toMatrix n F ∘ₗ StructAlg.equivFun.toLinearMap

/-- The determinant of a Hermitian matrix `x` in `H_n(ℍ[F])`, its Moore determinant
`det(x) := ∑_π sgn(π) ∏_{c ∈ π} Re(x_{c_1c_2} x_{c_2c_3} ⋯ x_{c_kc_1})`, as a polynomial in the
coordinates of `x`. -/
noncomputable def quaternionHermitianMatrixJordanDeterminant (n : ℕ) (F : Type*) [Field F] :
    Fin 1 → MvPolynomial (Fin (n * (2 * n - 1))) F :=
  fun _ => JordanAlgebrasQuaternionHermitianMatrices.mooreDet
    (JordanAlgebrasQuaternionHermitianMatrices.toMatrix n (MvPolynomial (Fin (n * (2 * n - 1))) F)
      fun a => X a)

/-- The inverse of a Hermitian matrix `x` in `H_n(ℍ[F])`,
`x⁻¹ := ((-1)^(n-1) / det(x)) ∑_{k < n} (-1)^k s_k(x) x^(n-1-k)`, where `det` is the Moore
determinant, `x^k` is the `k`-th matrix power, and the coefficients `s_k(x)` are given by the
generic minimal polynomial `det(λI - x) = ∑_{k ≤ n} (-1)^k s_k(x) λ^(n-k)`, the Moore determinant
of `λI - x` over the polynomials in `λ`: the coordinates of `x⁻¹` as rational functions of the
coordinates of `x` over a field `F`. -/
noncomputable def quaternionHermitianMatrixJordanInverse (n : ℕ) (F : Type*) [Field F] :
    Fin (n * (2 * n - 1)) → StraightLine.Division.RatFun (n * (2 * n - 1)) F :=
  let K := StraightLine.Division.RatFun (n * (2 * n - 1)) F
  let v := StraightLine.Division.vars (n * (2 * n - 1)) F
  let x := JordanAlgebrasQuaternionHermitianMatrices.toMatrix n K v
  let charPoly : Polynomial K := JordanAlgebrasQuaternionHermitianMatrices.mooreDet
    ((Polynomial.X : Polynomial K) • (1 : Matrix (Fin n) (Fin n) ℍ[Polynomial K]) -
      JordanAlgebrasQuaternionHermitianMatrices.toMatrix n (Polynomial K)
        fun a => Polynomial.C (v a))
  let s : ℕ → K := fun k => (-1) ^ k * charPoly.coeff (n - k)
  fun c => JordanAlgebrasQuaternionHermitianMatrices.coord n K c
    (((-1) ^ (n - 1) / JordanAlgebrasQuaternionHermitianMatrices.mooreDet x) •
      ∑ k ∈ range n, ((-1) ^ k * s k) • x ^ (n - 1 - k))

end Catalogue
